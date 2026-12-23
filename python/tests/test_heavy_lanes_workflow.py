# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The heavy-lanes workflow carries the C++ legs, the Python and Go shards, and one merge.

``.github/workflows/pr-heavy-lanes.yml`` gives every leg ``sliced_legs`` names
and every Python and Go shard a lane of its own, uploads each one's reports under a name
the merge job's download patterns reach, and the required check reports the
lanes and the merge together.  One more C++ lane records the whole tree's
census, and one job makes the Mull every C++ lane takes.  A slice or a shard
with no lane, a part whose artifact the merge cannot see, or a required check
that reads only one of the two jobs would each pass silently on the runner, so
the wiring is held here.
"""

from __future__ import annotations

import fnmatch
from pathlib import Path
from typing import cast

import yaml
from _toolchain_rows import INSTALL, ArchivePackage, PackageList, toolchain_key
from _workflows import JobId

from tools.mutation_cpp_legs import (
    CPP_LEGS_ENV,
    CPP_MERGE_STAGE,
    CPP_STAGE_ENV,
    sliced_legs,
)
from tools.mutation_go import (
    GO_MERGE_STAGE,
    GO_SHARDS,
    GO_SHARDS_ENV,
    GO_STAGE_ENV,
    ShardNumber,
    shard_binding,
)
from tools.mutation_python import (
    PYTHON_MERGE_STAGE,
    PYTHON_SHARDS,
    PYTHON_SHARDS_ENV,
    PYTHON_STAGE_ENV,
)
from tools.mutation_python import ShardNumber as PythonShard
from tools.mutation_python import shard_binding as python_shard_binding
from tools.mutation_rust import (
    RUST_JOBS,
    RUST_JOBS_ENV,
    RUST_MERGE_STAGE,
    RUST_STAGE_ENV,
    RustJob,
    job_binding,
)
from tools.pin_scope import PinGate

_WORKFLOW = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "pr-heavy-lanes.yml"
_MULL_JOB = JobId("mull")
_LANE_JOB = JobId("mutation-lane")
_MERGE_JOB = "mutation-merge"
_REQUIRED_JOB = "mutation"
_REQUIRED_CHECK = "mutation testing"
# The stage of the C++ lane that sweeps nothing and records the whole tree's census.
_CENSUS_STAGE = "census"

# Where the Mull build lies, in the job that makes it and in each lane that takes it.
_MULL_DIRECTORY = "~/mull-bin"

type Step = dict[str, object]
type Job = dict[str, object]
type MatrixEntry = dict[str, str | int]


def _jobs() -> dict[str, Job]:
    workflow = cast("dict[str, object]", yaml.safe_load(_WORKFLOW.read_text(encoding="utf-8")))
    return cast("dict[str, Job]", workflow["jobs"])


def _matrix() -> list[MatrixEntry]:
    strategy = cast("dict[str, object]", _jobs()[_LANE_JOB]["strategy"])
    matrix = cast("dict[str, object]", strategy["matrix"])
    return cast("list[MatrixEntry]", matrix["include"])


def _steps(job: str) -> list[Step]:
    return cast("list[Step]", _jobs()[job]["steps"])


def _installed(job: JobId) -> PackageList:
    """Return the packages a job's install from the toolchain cache names."""
    runs = [str(step.get("run", "")).strip() for step in _steps(job)]
    (run,) = (run for run in runs if INSTALL.fullmatch(run))
    return tuple(ArchivePackage(word) for word in run.split()[2:])


def _with(step: Step) -> dict[str, str]:
    return cast("dict[str, str]", step.get("with", {}))


def _env(step: Step) -> dict[str, str]:
    return cast("dict[str, str]", step.get("env", {}))


def _is_ccache_cache(step: Step) -> bool:
    """Say whether a step restores or saves the C++ legs' compiler cache."""
    return str(step.get("uses", "")).startswith("actions/cache/") and "ccache" in str(
        _with(step).get("key", "")
    )


def _artifact_name(lane: str) -> str:
    """Read the name a lane's upload step gives its artifact, with the lane substituted."""
    uploads = [
        _with(step)["name"]
        for step in _steps(_LANE_JOB)
        if str(step.get("uses", "")).startswith("actions/upload-artifact@")
    ]
    assert len(uploads) == 1
    return uploads[0].replace("${{ matrix.lane }}", lane)


def test_every_slice_is_one_leg_and_no_lane_sweeps_the_whole_tree() -> None:
    """One matrix entry per leg, named by its slice, and no entry sweeps more.

    The one C++ entry beside them is the census lane's, whose stage no sweep
    reads, since the sweep step does not run at it.
    """
    entries = _matrix()
    assert len({str(entry["lane"]) for entry in entries}) == len(entries)
    cpp = [entry for entry in entries if entry["binding"] == "cpp"]
    assert [entry["lane"] for entry in cpp if entry["stage"] == _CENSUS_STAGE] == ["cpp-census"]
    assert len(cpp) == len(sliced_legs()) + 1
    for leg in sliced_legs():
        legs = [entry for entry in cpp if entry["stage"] == str(leg.slice_no)]
        assert len(legs) == 1, str(leg)
        assert legs[0]["lane"] == leg.binding
        assert legs[0]["skip_cpp"] == ""
    for entry in entries:
        assert "slice" not in entry
        if entry["binding"] != "cpp":
            assert entry["stage"] == ""
        else:
            assert entry["stage"] != ""


def test_every_go_shard_is_one_lane_and_no_lane_sweeps_the_package_whole() -> None:
    """One matrix entry per shard, named as the shard reports, and only Go lanes carry one."""
    entries = _matrix()
    go = [entry for entry in entries if entry["binding"] == "go"]
    assert [(entry["lane"], entry["go_shard"]) for entry in go] == [
        (shard_binding(ShardNumber(n)), str(n)) for n in range(1, GO_SHARDS + 1)
    ]
    for entry in go:
        assert entry["skip_go"] == ""
    for entry in entries:
        if entry["binding"] != "go":
            assert entry["go_shard"] == ""


def test_every_python_shard_is_one_lane_and_no_lane_tests_every_mutant() -> None:
    """One matrix entry per shard, named as the shard reports, and only Python lanes carry one."""
    entries = _matrix()
    python = [entry for entry in entries if entry["binding"] == "python"]
    assert [(entry["lane"], entry["python_shard"]) for entry in python] == [
        (python_shard_binding(PythonShard(n)), str(n)) for n in range(1, PYTHON_SHARDS + 1)
    ]
    for entry in python:
        assert entry["skip_python"] == ""
    for entry in entries:
        if entry["binding"] != "python":
            assert entry["python_shard"] == ""


def test_every_rust_job_is_one_lane_and_no_lane_sweeps_the_crate_whole() -> None:
    """One matrix entry per job, named as the job reports, and only Rust lanes carry one."""
    entries = _matrix()
    rust = [entry for entry in entries if entry["binding"] == "rust"]
    assert [(entry["lane"], entry["rust_job"]) for entry in rust] == [
        (job_binding(RustJob(n)), str(n)) for n in range(1, RUST_JOBS + 1)
    ]
    for entry in rust:
        assert entry["skip_rust"] == ""
    for entry in entries:
        if entry["binding"] != "rust":
            assert entry["rust_job"] == ""


def test_the_sweep_step_hands_each_lane_its_slice() -> None:
    """The runner reads its slice from the environment the sweep step sets.

    Without it every leg sweeps the whole tree.
    """
    sweeps = [step for step in _steps(_LANE_JOB) if "tools.mutation_run" in str(step.get("run"))]
    assert len(sweeps) == 1
    assert _env(sweeps[0])[CPP_STAGE_ENV] == "${{ matrix.stage }}"
    assert _env(sweeps[0])[PYTHON_STAGE_ENV] == "${{ matrix.python_shard }}"
    assert _env(sweeps[0])[GO_STAGE_ENV] == "${{ matrix.go_shard }}"
    assert _env(sweeps[0])[RUST_STAGE_ENV] == "${{ matrix.rust_job }}"


def test_the_cpp_legs_keep_a_compiler_cache_of_their_own() -> None:
    """Each leg builds its slice, and the build is only affordable cached.

    The cache is what the launcher's extra-files hashing makes safe, and
    nothing else here would notice its absence: without a directory, a key and
    a save, every leg compiles into a cache thrown away when the job ends, and
    every lane stays green while paying the cold build every run.  Per lane,
    because a lane's objects are its own.
    """
    steps = _steps(_LANE_JOB)
    setup = [step for step in steps if "CCACHE_MAXSIZE" in str(step.get("run", ""))]
    assert len(setup) == 1
    # Containment, not equality: the step reads the lane's diff scope as well,
    # since a lane that sweeps nothing installs nothing (tools/mutation_scope.py).
    assert "matrix.binding == 'cpp'" in str(setup[0]["if"])
    caches = [step for step in steps if _is_ccache_cache(step)]
    # One restore and one save, both the C++ lanes' alone.
    assert len(caches) == 2
    assert {str(step["uses"]).split("@", maxsplit=1)[0] for step in caches} == {
        "actions/cache/restore",
        "actions/cache/save",
    }
    for step in caches:
        assert "matrix.binding == 'cpp'" in str(step["if"])
        key = str(_with(step)["key"])
        assert "${{ matrix.lane }}" in key
        # The toolchain deb key, verbatim: hashing the compiler by content
        # does not reach the LLVM runtime beside it, and that key pins it.
        assert toolchain_key(_installed(_LANE_JOB)) in key


def test_the_mull_build_is_cached_against_the_toolchain_it_was_built_with() -> None:
    """Mull's clang plugin and runners are built against the installed LLVM.

    The build script pins Mull's tag and LLVM's major version alone, so a new
    upstream release of the same major, which moves the toolchain deb key,
    would otherwise restore binaries built against the LLVM it replaces.
    """
    caches = {
        str(step["uses"]).split("@", maxsplit=1)[0]: _with(step)
        for step in _steps(_MULL_JOB)
        if _with(step).get("path") == _MULL_DIRECTORY
        and str(step.get("uses", "")).startswith("actions/cache")
    }
    assert set(caches) == {"actions/cache/restore", "actions/cache/save"}
    (key,) = {given["key"] for given in caches.values()}
    assert toolchain_key(_installed(_MULL_JOB)) in key


def test_every_cpp_lane_takes_the_mull_its_run_made() -> None:
    """One job hands Mull over wherever a C++ lane has work, and only C++ lanes take it.

    The upload waits on the scope alone: gated on a cache miss as the build is,
    it would leave every lane of a run that found Mull cached with none.  The
    lanes start on the preparation's success alone, so a Mull that did not
    build stops no other binding's lane.
    """
    uploads = [
        step
        for step in _steps(_MULL_JOB)
        if str(step.get("uses", "")).startswith("actions/upload-artifact@")
    ]
    assert len(uploads) == 1
    assert uploads[0]["if"] == "env.LANE_SWEEPS != '0'"
    downloads = [
        step
        for step in _steps(_LANE_JOB)
        if str(step.get("uses", "")).startswith("actions/download-artifact@")
        and _with(step)["name"] == _with(uploads[0])["name"]
    ]
    assert len(downloads) == 1
    assert downloads[0]["if"] == "env.LANE_SWEEPS != '0' && matrix.binding == 'cpp'"
    assert _with(uploads[0])["path"] == _with(downloads[0])["path"] == _MULL_DIRECTORY
    lanes = _jobs()[_LANE_JOB]
    assert lanes["needs"] == ["prepare", _MULL_JOB]
    assert lanes["if"] == "${{ !cancelled() && needs.prepare.result == 'success' }}"


def test_the_census_lane_records_the_census_and_the_first_leg_holds_its_own_sweep() -> None:
    """Each face of the census gate runs on one lane, and the census lane asks for its pins."""
    steps = _steps(_LANE_JOB)
    faces = {
        str(step["run"]).rsplit(" ", maxsplit=1)[1]: str(step["if"])
        for step in steps
        if "tools.check_cpp_slices_census" in str(step.get("run"))
    }
    assert set(faces) == {"--sweeps", "--census"}
    assert "matrix.stage == '1'" in faces["--sweeps"]
    assert f"matrix.stage == '{_CENSUS_STAGE}'" in faces["--census"]
    (asked,) = (
        str(step["run"]) for step in steps if "tools.mutation_scope" in str(step.get("run"))
    )
    assert f"matrix.stage == '{_CENSUS_STAGE}' && '--pin-gate {PinGate.CPP_SLICES_CENSUS}'" in asked


def test_the_cpp_legs_save_only_the_cache_their_run_used() -> None:
    """A leg's saved compiler cache is the working set of the run that built it.

    One step right after the restore zeroes the counters and takes the run's
    start, before the sweep builds; the eviction script runs with that start
    after the sweep and before the save, under the save's own condition once
    the start was taken.  ccache refreshes an entry on a hit, so an entry older
    than the start is one the run never read, and the script reads this run's
    counters to keep the cache whole for a run that compiled nothing or failed
    a compile.  Counters carried from earlier runs, an eviction after the save
    or under a narrower condition, each leave the saved cache other than the
    run's working set.
    """
    steps = _steps(_LANE_JOB)
    caches = [i for i, step in enumerate(steps) if _is_ccache_cache(step)]
    starts = [
        i for i, step in enumerate(steps) if "MUTATION_CACHE_START=" in str(step.get("run", ""))
    ]
    sweeps = [
        i
        for i, step in enumerate(steps)
        if str(step.get("name", "")).startswith("Mutation testing")
    ]
    evictions = [
        i
        for i, step in enumerate(steps)
        if "tools/mutation_ccache_evict.sh" in str(step.get("run", ""))
    ]
    assert len(caches) == 2
    assert len(starts) == len(sweeps) == len(evictions) == 1
    restore, save = caches
    assert str(steps[restore]["uses"]).startswith("actions/cache/restore@")
    assert restore + 1 == starts[0] < sweeps[0] < evictions[0] < save
    start = steps[starts[0]]
    assert start["run"] == (
        'ccache --zero-stats\necho "MUTATION_CACHE_START=$(date +%s)" >> "${GITHUB_ENV}"\n'
    )
    assert start["if"] == steps[restore]["if"]
    eviction = steps[evictions[0]]
    assert eviction["run"] == 'tools/mutation_ccache_evict.sh "${MUTATION_CACHE_START}"'
    # The save's condition and the start's presence: a leg that swept and then
    # failed saves, so it evicts first, and a leg whose counters were never
    # zeroed saves its cache as restored.
    save_if = str(steps[save]["if"])
    assert save_if.endswith(" }}")
    assert eviction["if"] == save_if.removesuffix(" }}") + " && env.MUTATION_CACHE_START != '' }}"


def test_the_merge_reads_every_part_and_no_other_lane() -> None:
    """One download per binding reaches each of its parts' artifacts and no other lane's."""
    downloads = [
        step
        for step in _steps(_MERGE_JOB)
        if str(step.get("uses", "")).startswith("actions/download-artifact@")
    ]
    assert len(downloads) == 4
    reaching = {
        binding: [
            _with(step)["path"]
            for step in downloads
            if all(
                fnmatch.fnmatchcase(_artifact_name(str(entry["lane"])), _with(step)["pattern"])
                == (entry["binding"] == binding)
                for entry in _matrix()
            )
        ]
        for binding in ("cpp", "python", "go", "rust")
    }
    assert all(len(found) == 1 for found in reaching.values()), reaching
    merges = [step for step in _steps(_MERGE_JOB) if "tools.mutation_run" in str(step.get("run"))]
    assert len(merges) == 1
    env = _env(merges[0])
    assert env[CPP_STAGE_ENV] == CPP_MERGE_STAGE
    assert env[CPP_LEGS_ENV] == reaching["cpp"][0]
    assert env[GO_STAGE_ENV] == GO_MERGE_STAGE
    assert env[GO_SHARDS_ENV] == reaching["go"][0]
    assert env[RUST_STAGE_ENV] == RUST_MERGE_STAGE
    assert env[RUST_JOBS_ENV] == reaching["rust"][0]
    assert env[PYTHON_STAGE_ENV] == PYTHON_MERGE_STAGE
    assert env[PYTHON_SHARDS_ENV] == reaching["python"][0]
    assert "ALETHEIA_MUTATION_SKIP_PYTHON" not in env
    assert "ALETHEIA_MUTATION_SKIP_GO" not in env
    assert "ALETHEIA_MUTATION_SKIP_CPP" not in env
    assert "ALETHEIA_MUTATION_SKIP_RUST" not in env


def test_the_merge_runs_whatever_the_lanes_did() -> None:
    """A Python or Rust failure must not erase the merged verdicts, so the merge always runs."""
    merge = _jobs()[_MERGE_JOB]
    assert merge["needs"] == [_LANE_JOB]
    assert merge["if"] == "${{ always() }}"


def test_the_required_check_reads_the_lanes_and_the_merge() -> None:
    """The required context keeps its name, needs both jobs, and refuses either's non-success."""
    required = _jobs()[_REQUIRED_JOB]
    assert required["name"] == _REQUIRED_CHECK
    assert sorted(cast("list[str]", required["needs"])) == sorted([_LANE_JOB, _MERGE_JOB])
    assert required["if"] == "${{ always() }}"
    steps = _steps(_REQUIRED_JOB)
    assert len(steps) == 1
    env = _env(steps[0])
    assert env["LANES_RESULT"] == f"${{{{ needs.{_LANE_JOB}.result }}}}"
    assert env["MERGE_RESULT"] == f"${{{{ needs.{_MERGE_JOB}.result }}}}"
    script = str(steps[0]["run"])
    assert '"${LANES_RESULT}" != "success"' in script
    assert '"${MERGE_RESULT}" != "success"' in script
