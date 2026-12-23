# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""A build-tree cache entry is saved only where there is a build tree.

A run that fails before the build leaves no tree, and a save then writes a
near-empty archive under that run's key.  The restore keys match by prefix,
newest first, so every later run finds that entry ahead of a real one,
restores nothing and rebuilds the kernel from scratch: measured 2026-09-21 at
about 1.4 kB against a built tree's 35 MB, and a 308-second rebuild in the job
that restored one, where a hit no-ops in 0.03s.  The workflows ask whether the
artifact the tree is for is there before they save it, and this holds them to
it, because the failure is silent on the runner that causes it and lands on
the next one.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from _workflows import CachePath, JobName, ShellText, StepId, every_job

if TYPE_CHECKING:
    from _workflows import JobSteps, Step

# What the presence step is called and what it reads, named once here because
# the test asserts both halves: the save waits on the step, and the step looks
# at the artifact rather than at some directory a failed run also leaves.
PRESENCE_ID = "build-tree-present"
PRESENCE_CONDITION = f"steps.{PRESENCE_ID}.outputs.present == 'true'"
# The presence step tests this file, rather than a directory a failed run also
# leaves behind: `dist-newstyle` exists after any cabal invocation, and a tree
# saved on the strength of it is the near-empty archive this guards against.
THE_TEST = "[ -f build/libaletheia-ffi.so ]"

# The gate that must have a tree handed to it: it builds over what the tree holds,
# then twice from clean, cleaning before each, and requires the three to agree, so
# without the tree the preparation built its first build would be a third clean
# one, and the library every job of the run loads would go uncompared.  Named by
# what it runs rather than by its job's name, which is the thing an edit renames.
THE_CLEAN_BUILD_GATE = "tools.check_reproducible_build"

# The file the preparation packs the kernel's tree into, as a job unpacks it.
KERNEL_TREE_FILE = ShellText("kernel-tree/kernel-tree.tar.zst")


def _saves_the_build_tree(step: Step) -> bool:
    """Say whether a step saves a build-tree cache entry, by its key rather than its name."""
    key = step.get("with", {}).get("key", "")
    return "actions/cache/save" in step.get("uses", "") and key.startswith("build-tree-")


def _build_tree_saves() -> list[tuple[JobSteps, Step]]:
    """Every build-tree save in every workflow, with its job beside it."""
    return [(job, step) for job in every_job() for step in job.steps if _saves_the_build_tree(step)]


def test_the_workflows_still_save_a_build_tree() -> None:
    """There is something to hold: a workflow set that saved none would pass vacuously."""
    assert _build_tree_saves(), "no workflow saves a build-tree cache entry"


def test_every_build_tree_save_waits_on_a_tree_being_there() -> None:
    """Each save is conditioned on the presence step, which reads the artifact itself."""
    for job, step in _build_tree_saves():
        assert PRESENCE_CONDITION in step.get("if", ""), (
            f"{job.label} saves a build tree without asking whether there is one"
        )
        presence = [entry for entry in job.steps if entry.get("id") == PRESENCE_ID]
        assert len(presence) == 1, f"{job.label} has {len(presence)} steps with id {PRESENCE_ID}"
        assert THE_TEST in presence[0].get("run", ""), (
            f"{job.label}'s presence step does not test {THE_TEST}, "
            "so a run that failed before the build could still call the tree present"
        )


def _caches_the_build_tree(step: Step) -> bool:
    """Say whether a step restores or saves a build-tree cache entry, by its key."""
    key = step.get("with", {}).get("key", "")
    return "actions/cache" in step.get("uses", "") and key.startswith("build-tree-")


def test_the_build_tree_is_restored_by_the_preparation_alone() -> None:
    """One job restores the newest saved tree and builds over it; every other takes what it built.

    It saves none, since its build type-checks the runtime closure at most.
    """
    restoring = [
        job
        for job in every_job()
        if any(
            _caches_the_build_tree(step) and "actions/cache/restore" in step.get("uses", "")
            for step in job.steps
        )
    ]
    assert [job.label for job in restoring] == [JobName("prepare.yml:kernel")]
    assert not any(_saves_the_build_tree(step) for step in restoring[0].steps)


def test_the_clean_build_gate_builds_over_the_tree_the_run_built() -> None:
    """The lane running the reproducible-build gate unpacks the kernel's tree first, saving none.

    The gate's claim is that the library a build over another tree's history
    makes, the one every job of the run loads, is that of two clean builds, and
    it reads that library from the tree unpacked before it runs.  Saving stays
    with the sweep that type-checks every module.
    """
    lanes = [
        job
        for job in every_job()
        if any(THE_CLEAN_BUILD_GATE in step.get("run", "") for step in job.steps)
    ]
    assert lanes, f"no job runs {THE_CLEAN_BUILD_GATE}"
    for job in lanes:
        gate = next(
            n for n, step in enumerate(job.steps) if THE_CLEAN_BUILD_GATE in step.get("run", "")
        )
        unpacks = [n for n, step in enumerate(job.steps) if KERNEL_TREE_FILE in step.get("run", "")]
        assert unpacks, f"{job.label} runs the clean-build gate over no tree the run built"
        assert all(n < gate for n in unpacks), f"{job.label} unpacks its tree after the gate"
        assert not any(_saves_the_build_tree(step) for step in job.steps), (
            f"{job.label} runs the clean-build gate and saves a build tree"
        )


# Where Agda writes interface files: under the project root, never beside the
# MAlonzo output in `build/`.  A tree cached without this directory hands the
# proof gate a cold closure on every run, since the proof-only modules reach no
# other cached artifact: measured 2026-09-22 on a docs-only pull request whose
# run restored a 35 MB tree, 831 s for the proof gate against 26 s warm.
THE_INTERFACE_DIR = "_build"

# The sweep that type-checks every module of the tree, proof-only ones
# included, so the interface directory it leaves behind is complete.  A build
# lane checks the runtime closure at most, and a cache key is immutable: were
# such a lane to save first, that commit's entry would lack the proof
# interfaces for good, and every later prefix match would inherit the gap.
THE_WHOLE_TREE_SWEEP = "tools.run_ci --iwyu-all"


def _build_tree_cache_steps() -> list[Step]:
    """Every build-tree restore and save in every workflow."""
    return [step for job in every_job() for step in job.steps if _caches_the_build_tree(step)]


def _cached_paths(step: Step) -> list[CachePath]:
    """Read the path list a cache step names, one entry per line."""
    raw = step.get("with", {}).get("path", "")
    return [CachePath(line.strip()) for line in raw.splitlines() if line.strip()]


def test_every_build_tree_cache_step_names_one_path_set_holding_the_interfaces() -> None:
    """One path set everywhere, and the interface directory is in it.

    The platform hashes the path list into an entry's version, so a restore
    listing a different set than the save misses however the key matches;
    and the set carries the interface directory, or the gate the tree exists
    to warm runs cold.
    """
    steps = _build_tree_cache_steps()
    assert steps, "no workflow caches a build tree"
    sets = {tuple(_cached_paths(step)) for step in steps}
    assert len(sets) == 1, f"the build-tree cache steps name {len(sets)} path sets: {sorted(sets)}"
    (paths,) = sets
    assert THE_INTERFACE_DIR in paths, (
        f"the build-tree cache omits {THE_INTERFACE_DIR}, where Agda writes its interfaces"
    )


def test_only_the_whole_tree_sweep_saves_the_build_tree() -> None:
    """Each saver's job runs the sweep that type-checks every module before the save."""
    for job, save in _build_tree_saves():
        before = job.steps[: job.steps.index(save)]
        assert any(THE_WHOLE_TREE_SWEEP in step.get("run", "") for step in before), (
            f"{job.label} saves a build tree without running {THE_WHOLE_TREE_SWEEP} first, "
            "so the interfaces it saves are at most the runtime closure's"
        )


# The step naming the installed clang build, which every build-tree key carries:
# the tree's C objects are that clang's, and a key not naming it would hand a
# job objects another clang build made, which a clean build of the same sources
# does not reproduce (measured on PR 484: 20261108's objects under 20261116).
CLANG_BUILD_ID = StepId("clang-build")
CLANG_BUILD_OUTPUT = f"${{{{ steps.{CLANG_BUILD_ID}.outputs.build }}}}"
CLANG_BUILD_RUN = (
    'echo "build=$(clang-23 --version | sha256sum | cut -c1-16)" >> "${GITHUB_OUTPUT}"'
)
THE_TOOLCHAIN_INSTALL = "cpp/toolchain/install.sh ~/llvm-cache"


def test_every_build_tree_key_names_the_clang_build_its_job_installed() -> None:
    """Each key and restore prefix carries the naming step's output, taken after the install.

    The naming step runs under the install's own condition, after it and
    before the cache step, so the key names the clang the tree is built with.
    """
    held = 0
    for job in every_job():
        for at, step in enumerate(job.steps):
            if not _caches_the_build_tree(step):
                continue
            given = step.get("with", {})
            assert CLANG_BUILD_OUTPUT in given.get("key", ""), job.label
            assert all(
                CLANG_BUILD_OUTPUT in line
                for line in given.get("restore-keys", "").splitlines()
                if line.strip()
            ), job.label
            ids = [entry.get("id") for entry in job.steps]
            assert ids.count(CLANG_BUILD_ID) == 1, job.label
            named = ids.index(CLANG_BUILD_ID)
            install = next(
                index
                for index, entry in enumerate(job.steps)
                if THE_TOOLCHAIN_INSTALL in entry.get("run", "")
            )
            assert install < named < at, job.label
            assert job.steps[named].get("run", "").strip() == CLANG_BUILD_RUN, job.label
            assert job.steps[named].get("if") == job.steps[install].get("if"), job.label
            held += 1
    assert held > 0
