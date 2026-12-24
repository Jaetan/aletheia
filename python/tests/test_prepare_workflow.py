# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""One workflow makes GHC, Agda and the kernel's tree once per run, and every job takes them whole.

``.github/workflows/prepare.yml`` installs Agda where the caches hold none,
builds the kernel library, and hands both to the jobs of the workflow that
called it.  A job that compiled either beside its own work would pass its time
limit whenever a cache is empty; one that needs no preparation would start with
the caches it reads still unfilled; and a tar file packed under one name and
unpacked under another stops every lane.  None of these shows before a run on
GitHub, so the wiring is held here.
"""

from __future__ import annotations

import shlex
from typing import TYPE_CHECKING, Final, NamedTuple

import pytest
from _workflows import (
    WORKFLOWS,
    ActionRef,
    ArtifactName,
    CacheKey,
    CachePath,
    CachePaths,
    IfExpression,
    JobId,
    JobName,
    ShellText,
    StepIndex,
    jobs_of,
    needed_by,
    whole_jobs,
)

from tools import benchmark_scope, coverage_run, mutation_run
from tools._common import RelPath
from tools.mutation_run import REPO_ROOT

if TYPE_CHECKING:
    from collections.abc import Callable
    from pathlib import Path

    from _workflows import Step, WorkflowJob

_PREPARE_FILE = "prepare.yml"
_CALL = ActionRef(f"./.github/workflows/{_PREPARE_FILE}")
_TOOLCHAIN_JOB = JobId("toolchain")
_KERNEL_JOB = JobId("kernel")

_AGDA_INSTALL = ShellText('cabal install "Agda-')
_GHC_SETUP = ShellText("ghcup install cabal ")
_GHC_KEY = CacheKey("ghc${{ env.GHC_VERSION }}-noble-v2")
_STORE_KEY = CacheKey(
    "cabal-${{ runner.os }}-ghc${{ env.GHC_VERSION }}-agda${{ env.AGDA_VERSION }}-"
    + "${{ hashFiles('shake.cabal') }}-v3"
)
# What a job builds or checks the kernel with, which reads both.
_BUILDS = (
    ShellText("cabal run shake"),
    ShellText("-m tools.run_ci"),
    ShellText("-m tools.check_reproducible_build"),
)
# The answer of the preparation's lookups, as each later step of the job reads it.
_MADE = IfExpression("env.TOOLCHAIN_CACHED != 'true'")


class _HandOver(NamedTuple):
    """One artifact: its name, and the tar file it holds as each end spells its place."""

    name: ArtifactName
    maker: JobId

    @property
    def packed(self) -> ShellText:
        """Where the making job packs the file."""
        return ShellText(f'--file "${{RUNNER_TEMP}}/{self.name}.tar.zst"')

    @property
    def uploaded(self) -> CachePaths:
        """The file as the upload names it."""
        return CachePaths(f"${{{{ runner.temp }}}}/{self.name}.tar.zst")

    @property
    def downloaded(self) -> CachePaths:
        """The directory a taking job downloads the artifact to."""
        return CachePaths(f"${{{{ runner.temp }}}}/{self.name}")

    @property
    def unpacked(self) -> ShellText:
        """The file as a taking job unpacks it."""
        return ShellText(f'--file "${{RUNNER_TEMP}}/{self.name}/{self.name}.tar.zst"')


_TOOLCHAIN = _HandOver(ArtifactName("toolchain"), _TOOLCHAIN_JOB)
_KERNEL_TREE = _HandOver(ArtifactName("kernel-tree"), _KERNEL_JOB)


def _where(steps: list[Step], found: Callable[[Step], bool]) -> list[StepIndex]:
    return [StepIndex(n) for n, step in enumerate(steps) if found(step)]


def _one(steps: list[Step], found: Callable[[Step], bool]) -> StepIndex:
    (position,) = _where(steps, found)
    return position


def _runs(text: ShellText) -> Callable[[Step], bool]:
    return lambda step: text in _script(step)


def _restores(key: CacheKey) -> Callable[[Step], bool]:
    """Whether a step restores the entry of exactly ``key``, a lookup being none."""

    def found(step: Step) -> bool:
        given = step.get("with", {})
        restores = step.get("uses", "").startswith("actions/cache/restore@")
        return restores and given.get("key") == key and "lookup-only" not in given

    return found


def _moves(action: ActionRef, name: ArtifactName) -> Callable[[Step], bool]:
    """Whether a step uploads or downloads, as ``action`` does, the artifact ``name``."""

    def found(step: Step) -> bool:
        uses = step.get("uses", "").startswith(f"{action}@")
        return uses and step.get("with", {}).get("name") == name

    return found


_UPLOAD = ActionRef("actions/upload-artifact")
_DOWNLOAD = ActionRef("actions/download-artifact")


def _steps(entry: WorkflowJob) -> list[Step]:
    """Return a job's steps, none where it calls another workflow."""
    return entry.job.get("steps", [])


def _script(step: Step) -> ShellText:
    """Return a step's script, the empty one where it uses an action."""
    return step.get("run", ShellText(""))


def _prepare_steps(job_id: JobId) -> list[Step]:
    (entry,) = (
        entry
        for entry in whole_jobs()
        if entry.path.name == _PREPARE_FILE and entry.job_id == job_id
    )
    return _steps(entry)


def _taking() -> list[WorkflowJob]:
    """Every job that sets GHC up, but the one that makes it."""
    return [
        entry
        for entry in whole_jobs()
        if _where(_steps(entry), _runs(_GHC_SETUP))
        and entry.label != JobName(f"{_PREPARE_FILE}:{_TOOLCHAIN_JOB}")
    ]


def test_agda_is_installed_by_the_preparation_alone() -> None:
    """One job of the tree compiles Agda."""
    installing = [
        entry.label for entry in whole_jobs() if _where(_steps(entry), _runs(_AGDA_INSTALL))
    ]
    assert installing == [JobName(f"{_PREPARE_FILE}:{_TOOLCHAIN_JOB}")]


def test_every_job_that_sets_ghc_up_waits_on_the_preparation() -> None:
    """Each needs the job calling the preparation, and the kernel the toolchain it is built with."""
    taking = _taking()
    assert taking, "no job takes the toolchain"
    for entry in taking:
        needed = needed_by(entry.job)
        if entry.path.name == _PREPARE_FILE:
            assert needed == [_TOOLCHAIN_JOB], entry.label
            continue
        jobs = jobs_of(entry.path)
        calls = [job_id for job_id in needed if jobs[job_id].get("uses") == _CALL]
        assert len(calls) == 1, f"{entry.label} sets GHC up and needs no preparation"


def _every_binding_is_swept() -> bool:
    return mutation_run.bindings_in_scope(REPO_ROOT) is None


def _every_binding_is_covered() -> bool:
    return coverage_run.coverage_scope(REPO_ROOT) is None


def _the_benchmark_measures() -> bool:
    return benchmark_scope.lane_measures(REPO_ROOT)


class _ScopedWorkflow(NamedTuple):
    """A workflow whose lanes ask what a diff moves, and whether the answer is everything."""

    file: RelPath
    runs_everything: Callable[[], bool]


_SCOPED: Final = [
    _ScopedWorkflow(RelPath("pr-heavy-lanes.yml"), _every_binding_is_swept),
    _ScopedWorkflow(RelPath("pr-build-lanes.yml"), _every_binding_is_covered),
    _ScopedWorkflow(RelPath("benchmark.yml"), _the_benchmark_measures),
]


@pytest.mark.parametrize("scoped", _SCOPED, ids=[scoped.file for scoped in _SCOPED])
def test_a_change_to_a_scoped_workflow_or_to_one_it_calls_runs_every_lane(
    monkeypatch: pytest.MonkeyPatch, scoped: _ScopedWorkflow
) -> None:
    """The lines that make what a lane loads move it, in whichever workflow file they stand."""
    path = WORKFLOWS / scoped.file
    called = [RelPath(uses[2:]) for job in jobs_of(path).values() if (uses := job.get("uses"))]
    assert called == [RelPath(f".github/workflows/{_PREPARE_FILE}")]
    for moved in (RelPath(f".github/workflows/{scoped.file}"), *called):

        def changed(_root: Path, moved: RelPath = moved) -> list[RelPath]:
            return [moved]

        monkeypatch.setattr(mutation_run, "branch_changes", changed)
        assert scoped.runs_everything(), f"a change to {moved} runs no lane of {scoped.file}"


def _missed(step: Step) -> IfExpression:
    """Spell that a cache restored by ``step`` missed."""
    return IfExpression(f"steps.{step.get('id')}.outputs.cache-hit != 'true'")


def _gate(step: Step) -> IfExpression:
    """Return a step's condition, the empty one where it has none."""
    return step.get("if", IfExpression(""))


def test_every_job_takes_the_toolchain_from_the_caches_or_from_the_run() -> None:
    """GHC and the store are restored by exact key, and unpacked from the run where one missed.

    A restore by prefix would bring another shake.cabal's store and read as a
    miss anyway; the download waits on both restores, under the lane's own
    condition where the job has one; and all of it runs before anything builds.
    """
    for entry in _taking():
        steps = _steps(entry)
        ghc, store = _one(steps, _restores(_GHC_KEY)), _one(steps, _restores(_STORE_KEY))
        download = _one(steps, _moves(_DOWNLOAD, _TOOLCHAIN.name))
        unpack = _one(steps, _runs(_TOOLCHAIN.unpacked))
        builds = [n for text in _BUILDS for n in _where(steps, _runs(text))]
        assert _one(steps, _runs(_GHC_SETUP)) < ghc < store < download < unpack, entry.label
        assert builds, entry.label
        assert unpack < min(builds), f"{entry.label} builds before it has the toolchain"
        assert "restore-keys" not in steps[store].get("with", {}), entry.label
        assert steps[download].get("with", {}).get("path") == _TOOLCHAIN.downloaded, entry.label
        either = f"{_missed(steps[ghc])} || {_missed(steps[store])}"
        lane = _gate(steps[ghc])
        wanted = f"{lane} && ({either})" if lane else either
        assert _gate(steps[store]) == lane, entry.label
        assert _gate(steps[download]) == _gate(steps[unpack]) == wanted, entry.label


def test_every_job_that_builds_takes_the_kernel_s_tree_but_the_release() -> None:
    """Each unpacks the tree before it builds, under the condition its toolchain has.

    The release ships what it builds from empty, so it takes no tree.
    """
    without: list[JobName] = []
    for entry in _taking():
        steps = _steps(entry)
        downloads = _where(steps, _moves(_DOWNLOAD, _KERNEL_TREE.name))
        if not downloads:
            without.append(entry.label)
            continue
        (download,) = downloads
        unpack = _one(steps, _runs(_KERNEL_TREE.unpacked))
        builds = [n for text in _BUILDS for n in _where(steps, _runs(text))]
        assert _one(steps, _runs(_TOOLCHAIN.unpacked)) < download < unpack < min(builds), (
            entry.label
        )
        assert steps[download].get("with", {}).get("path") == _KERNEL_TREE.downloaded, entry.label
        lane = _gate(steps[_one(steps, _restores(_GHC_KEY))])
        assert _gate(steps[download]) == _gate(steps[unpack]) == lane, entry.label
    assert without == [
        JobName(f"{_PREPARE_FILE}:{_KERNEL_JOB}"),
        JobName("release.yml:release"),
    ]


def _packed_paths(script: ShellText) -> list[CachePath]:
    """Return what a pack step's tar names, after the file it writes."""
    words = shlex.split(script)
    return [CachePath(word) for word in words[words.index("--file") + 2 :]]


def _cached_paths(step: Step) -> list[CachePath]:
    """Return the paths a cache step names, one per line, with ``~`` as a script spells it."""
    lines = step.get("with", {}).get("path", "").splitlines()
    return [CachePath(line.strip().replace("~", "${HOME}")) for line in lines if line.strip()]


def test_the_preparation_packs_what_its_caches_hold_and_uploads_that_file() -> None:
    """Each artifact is one tar of the paths the matching cache holds, uploaded as packed.

    GHC's directory joins the store's, and the kernel's tree is the set of paths
    the build tree is cached under, whose list ``test_build_tree_cache_guard``
    holds.  A second attempt uploads the name again, so the upload overwrites.
    """
    steps = _prepare_steps(_TOOLCHAIN_JOB)
    store = steps[_one(steps, _restores(_STORE_KEY))]
    tree_steps = _prepare_steps(_KERNEL_JOB)
    tree = next(
        step for step in tree_steps if step.get("with", {}).get("key", "").startswith("build-tree-")
    )
    held = (
        (_TOOLCHAIN, [CachePath("${GHC_DIR}"), *_cached_paths(store)]),
        (_KERNEL_TREE, _cached_paths(tree)),
    )
    for artifact, paths in held:
        making = _prepare_steps(artifact.maker)
        pack = _one(making, _runs(artifact.packed))
        upload = _one(making, _moves(_UPLOAD, artifact.name))
        assert pack < upload, artifact.name
        assert _packed_paths(_script(making[pack])) == paths, artifact.name
        given = making[upload].get("with", {})
        assert given.get("path") == artifact.uploaded, artifact.name
        assert given.get("overwrite") == "true", artifact.name
        assert given.get("if-no-files-found") == "error", artifact.name
        assert _gate(making[pack]) == _gate(making[upload]), artifact.name


def test_the_preparation_makes_the_toolchain_wherever_a_cache_lacks_it() -> None:
    """The answer reads both lookups, each of the entry the job restores, and all else waits on it.

    The hand-over waits on nothing more: a run whose restore then hit still
    promised its lanes an artifact, since a lane's own restore can miss.
    """
    steps = _prepare_steps(_TOOLCHAIN_JOB)
    lookups = _where(steps, lambda step: step.get("with", {}).get("lookup-only") == "true")
    answer = _one(steps, _runs(ShellText("TOOLCHAIN_CACHED=")))
    assert [steps[n].get("with", {}).get("key") for n in lookups] == [_GHC_KEY, _STORE_KEY]
    for lookup, key in zip(lookups, (_GHC_KEY, _STORE_KEY), strict=True):
        restore = steps[_one(steps, _restores(key))]
        given, wanted = steps[lookup].get("with", {}), restore.get("with", {})
        assert given.get("path") == wanted.get("path"), key
    both = " && ".join(f"steps.{steps[n].get('id')}.outputs.cache-hit == 'true'" for n in lookups)
    assert f"TOOLCHAIN_CACHED=${{{{ {both} }}}}" in _script(steps[answer])
    assert max(lookups) < answer
    for step in steps[answer + 1 :]:
        assert _gate(step).startswith(_MADE), step.get("name")
    upload = steps[_one(steps, _moves(_UPLOAD, _TOOLCHAIN.name))]
    assert _gate(upload) == _MADE
