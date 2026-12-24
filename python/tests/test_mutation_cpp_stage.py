# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests for the C++ lane in stages (``tools.mutation_cpp``).

Unset, the stage sweeps the tree whole in one process.  A leg sweeps one
slice of it, reports as its own binding, and is never judged: it has read
none of the other slices.  The merge sweeps nothing, reads the legs' reports
from a directory, unions the slices, and refuses a leg that is missing,
doubled, or from another commit.  The merge of the legs must equal the
one-process run over the tree.

Two refusals belong to slicing alone, and both stand for a file the partition
never claimed: two slices carrying one identifier, which is that file mutated
by every slice, and a union short of the recorded census, which is that file
mutated by none.  The census rules are held on the whole tree's census and
on the union alike, never on one leg's.
"""

from __future__ import annotations

import contextlib
import json
import sqlite3
from typing import TYPE_CHECKING, Literal, NewType

import pytest
from _planted_document import refusal_of

from tools import mutation_cpp, mutation_cpp_runs, mutation_run
from tools._common import EnvName, EnvValue, RelPath
from tools._documents import DocumentText, ItemPlace
from tools.mutation_cpp import elements_counts, run_cpp, union_slices
from tools.mutation_cpp_census import BOOL_CALL_MUTATOR, SCALAR_CALL_MUTATOR
from tools.mutation_cpp_elements import (
    ColumnNumber,
    LineNumber,
    MullPath,
    MutantId,
    MutatorName,
    SourceLine,
    read_elements,
)
from tools.mutation_cpp_legs import (
    CPP_LEGS_ENV,
    CPP_MERGE_STAGE,
    CPP_STAGE_ENV,
    CppLeg,
    is_cpp_leg,
    sliced_legs,
)
from tools.mutation_cpp_pointer_calls import POINTER_CALL_MUTATOR
from tools.mutation_cpp_runs import CPP_LEG_RUNS_SUFFIX, CPP_RUNS_REPORT
from tools.mutation_cpp_slices import CPP_SLICES, SuiteRuns
from tools.mutation_report import MutantCount
from tools.mutation_routes import MULL_TIMEDOUT

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence
    from pathlib import Path

    from tools._documents import Step

_SHA = "testsha"

# The fixture's one file, as Mull names it, every mutant on its first line.
_FILE = MullPath("/tree/cpp/src/a.cpp")
# A slice's number, as the stage variable names it.
_SliceNo = NewType("_SliceNo", int)


def _ident(mutator: MutatorName, column: ColumnNumber) -> MutantId:
    """Name a mutant as the plugin does, at the column given on the fixture's line."""
    return MutantId(f"{mutator}:{_FILE}:1:{column}:1:{column}:{column:x}.0")


def _mutator_of(ident: MutantId) -> MutatorName:
    return MutatorName(ident.partition(":")[0])


def _column_of(ident: MutantId) -> ColumnNumber:
    return ColumnNumber(int(ident.split(":")[3]))


def _six_part(ident: MutantId) -> MutantId:
    """Cut a name to six parts, as a plugin built without its unique identifiers writes it."""
    return MutantId(ident.rsplit(":", 1)[0])


def _slice_mutants(base: ColumnNumber) -> tuple[MutantId, ...]:
    """Plant the three mutants of one slice, at columns from ``base``.

    A bool-call site and its scalar twin at one start, as the census rules
    want, and a pointer-call mutant on a call that can answer null.
    """
    site = ColumnNumber(base + 1)
    return (
        _ident(BOOL_CALL_MUTATOR, site),
        _ident(SCALAR_CALL_MUTATOR, site),
        _ident(POINTER_CALL_MUTATOR, ColumnNumber(base + 3)),
    )


# What each slice carries. The slices partition the files, so no
# identifier is in two of them; that is the property the merge checks, and the
# fixture is built to have it so that breaking it is a test of its own.
_SLICE_MUTANTS: Mapping[_SliceNo, tuple[MutantId, ...]] = {
    _SliceNo(number): _slice_mutants(ColumnNumber(number * 10))
    for number in range(1, CPP_SLICES + 1)
}
_ALL_MUTANTS = tuple(mutant for mutants in _SLICE_MUTANTS.values() for mutant in mutants)

# What the sweep lets live, whichever leg reads it.
_SURVIVORS = {_SLICE_MUTANTS[_SliceNo(1)][0]}


# The first slice's bool-call site and its twin: a broken census moves the
# twin off the site and cuts the site's name to six parts.
_BOOL_CALL = _SLICE_MUTANTS[_SliceNo(1)][0]
_SCALAR_TWIN = _SLICE_MUTANTS[_SliceNo(1)][1]


def _elements(
    mutants: Sequence[MutantId], survivors: set[MutantId], *, broken: bool = False
) -> dict[str, object]:
    """Build an Elements report over the mutants given, those named surviving.

    Broken, the report breaks every census rule a leg's report can: the
    first slice's scalar twin starts one column past its bool-call site, and
    that site's name lacks its seventh part.
    """
    return {
        "files": {
            _FILE: {
                "mutants": [
                    {
                        "id": _six_part(mutant) if broken and mutant == _BOOL_CALL else mutant,
                        "status": "Survived" if mutant in survivors else "Killed",
                        "mutatorName": _mutator_of(mutant),
                        "location": {
                            "start": {
                                "line": 1,
                                "column": _column_of(mutant)
                                + (1 if broken and mutant == _SCALAR_TWIN else 0),
                            }
                        },
                    }
                    for mutant in mutants
                ]
            }
        }
    }


def _leg_mutants(leg: CppLeg) -> tuple[MutantId, ...]:
    """Name the mutants a leg's build carries: its slice's, or the whole surface."""
    return _ALL_MUTANTS if leg.slice_no is None else _SLICE_MUTANTS[_SliceNo(leg.slice_no)]


def _write_leg_reports(
    artifact_dir: Path, leg: CppLeg, *, broken: bool = False
) -> Mapping[str, object]:
    """Write the three reports Mull writes for one leg and the runs it writes, return its Elements.

    Every mutant costs one suite run, so the slices sum to what the whole
    sweep costs.
    """
    elements = _elements(_leg_mutants(leg), _SURVIVORS, broken=broken)
    _ = (artifact_dir / f"{leg.report_name}.json").write_text(json.dumps(elements))
    _ = (artifact_dir / f"{leg.report_name}.txt").write_text("[info] Mutation score: 66%\n")
    runs = {RelPath("cpp/src/a.cpp"): SuiteRuns(len(_leg_mutants(leg)))}
    _ = (artifact_dir / f"{leg.report_name}{CPP_LEG_RUNS_SUFFIX}").write_text(json.dumps(runs))
    # closing() closes the connection; sqlite3's own context manager only
    # commits, which would leave the file open until a collection.
    with contextlib.closing(sqlite3.connect(artifact_dir / f"{leg.report_name}.sqlite")) as conn:
        _ = conn.execute(
            "CREATE TABLE mutant (mutant_id TEXT, execution_status INT, exit_status INT,"
            + " stdout TEXT, stderr TEXT)"
        )
        conn.commit()
    return elements


def _fixture_census() -> int:
    """Stand in for ``recorded_total_mutants`` with the fixture's own surface."""
    return len(_ALL_MUTANTS)


def _null_reading_line(_file: RelPath, _line: LineNumber) -> SourceLine:
    """Stand in for the tree's source with a line whose call can answer null."""
    return SourceLine("    return process_fn_(state.get(), &text);")


def _message_line(_file: RelPath, _line: LineNumber) -> SourceLine:
    """Stand in for the tree's source with a line reading an exception's message."""
    return SourceLine("        return Error{e.what()};")


def _fixed_sha(_root: Path | None = None) -> str:
    """Stand in for ``short_sha`` with a constant under the sandbox."""
    return _SHA


def _fixture_domain(_root: Path, _config: Path) -> list[RelPath]:
    """Stand in for ``slice_domain`` with the fixture's one file, so no tree is listed."""
    return [RelPath("cpp/src/a.cpp")]


# The mutant a sweep can be told the runner ended at its cap.
_TIMED_OUT_MUTANT = _SCALAR_TWIN


def _time_out(sqlite_path: Path) -> None:
    """Record in one leg's census that the runner ended the timed-out mutant at its cap."""
    with contextlib.closing(sqlite3.connect(sqlite_path)) as conn:
        _ = conn.execute(
            "INSERT INTO mutant VALUES (?, ?, ?, ?, ?)",
            (_TIMED_OUT_MUTANT, MULL_TIMEDOUT, -1, "", ""),
        )
        conn.commit()


def _fake_sweeps(
    monkeypatch: pytest.MonkeyPatch,
    swept: list[str],
    *,
    timed_out: bool = False,
    broken: bool = False,
) -> None:
    """Replace the build-and-sweep of a leg by writing its reports, recording which ran."""

    def sweep(
        _cmake: str, _mull: str, _build_dir: Path, artifact_dir: Path, leg: CppLeg
    ) -> tuple[str, Mapping[str, object]]:
        swept.append(str(leg))
        elements = _write_leg_reports(artifact_dir, leg, broken=broken)
        if timed_out and _TIMED_OUT_MUTANT in _leg_mutants(leg):
            _time_out(artifact_dir / f"{leg.report_name}.sqlite")
        return f"=== {leg} leg ===\n", elements

    monkeypatch.setattr(mutation_cpp, "check_cpp_tools", lambda: ("cmake", "mull-runner-23"))
    monkeypatch.setattr(mutation_cpp, "_sweep_cpp_lane", sweep)
    monkeypatch.setattr(mutation_cpp, "short_sha", _fixed_sha)
    # The fixture's surface is nine mutants, not the repository's census, so
    # the census is the fixture's; the refusal it exists for has its own test.
    monkeypatch.setattr(mutation_cpp, "recorded_total_mutants", _fixture_census)
    # The fixture's files are not the repository's.
    monkeypatch.setattr(mutation_cpp, "_repo_line", _null_reading_line)
    # The weights' drift line is computed over the fixture's file, not the tree's.
    monkeypatch.setattr(mutation_cpp_runs, "slice_domain", _fixture_domain)


def _stage(monkeypatch: pytest.MonkeyPatch, value: str | None) -> None:
    if value is None:
        monkeypatch.delenv(CPP_STAGE_ENV, raising=False)
    else:
        monkeypatch.setenv(CPP_STAGE_ENV, value)


def test_unset_stage_sweeps_the_tree_whole(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """The whole lane in one process: the tree swept whole, one verdict."""
    swept: list[str] = []
    _fake_sweeps(monkeypatch, swept)
    _stage(monkeypatch, None)
    report = run_cpp(tmp_path)
    assert swept == ["cpp"]
    assert report.error is None
    assert report.binding == "cpp"
    assert (report.total_mutants, report.survived) == (len(_ALL_MUTANTS), 1)
    merged = read_elements(json.loads((tmp_path / "cpp-mull.json").read_text()))
    statuses = {m["id"]: m["status"] for m in merged["files"][_FILE]["mutants"]}
    assert statuses[_SLICE_MUTANTS[_SliceNo(1)][0]] == "Survived"
    assert statuses[_SLICE_MUTANTS[_SliceNo(2)][0]] == "Killed"


def test_a_mutant_that_timed_out_is_neither_killed_nor_survived(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The census's timeout route reaches the report, and a ceiling of 0 refuses the sweep.

    The lane reads a mutant ended at the runner's cap as no verdict: it
    leaves the killed count, and the drift gate refuses the run.
    """
    _fake_sweeps(monkeypatch, [], timed_out=True)
    _stage(monkeypatch, None)
    report = run_cpp(tmp_path)
    assert report.error is None
    assert (report.killed, report.survived, report.observed.timeouts) == (
        len(_ALL_MUTANTS) - 2,
        1,
        1,
    )
    verdict = mutation_run.drift_for(
        report, {"cpp": {"baseline": {"survivors": 1, "timeout_ceiling": 0}}}
    )
    assert verdict["status"] == "regression"


@pytest.mark.parametrize("leg", sliced_legs(), ids=str)
def test_a_leg_sweeps_its_slice_alone_and_is_its_own_binding(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, leg: CppLeg
) -> None:
    """A leg sweeps one slice, reports as ``cpp-<slice>``, writes no merged report."""
    swept: list[str] = []
    _fake_sweeps(monkeypatch, swept)
    _stage(monkeypatch, str(leg.slice_no))
    report = run_cpp(tmp_path)
    assert swept == [str(leg)]
    assert report.error is None
    assert report.binding == leg.binding
    assert report.total_mutants == len(_SLICE_MUTANTS[_SliceNo(leg.slice_no or 1)])
    assert not (tmp_path / "cpp-mull.json").exists()
    assert (tmp_path / f"{leg.report_name}.json").is_file()


def test_a_leg_is_recorded_and_never_judged() -> None:
    """A leg's survivors exceed the baseline and the verdict is still not a regression."""
    leg = sliced_legs()[0]
    report = mutation_run.MutationReport(leg.binding, "mull", 1, 2, "")
    verdict = mutation_run.drift_for(report, {"cpp": {"baseline": {"survivors": 0}}})
    assert verdict == {"status": "leg", "observed_survivors": 2}
    assert is_cpp_leg(report.binding)
    assert not is_cpp_leg("cpp")
    assert not is_cpp_leg(f"cpp-{CPP_MERGE_STAGE}")
    assert not is_cpp_leg(f"cpp-{CPP_SLICES + 1}")


def test_a_leg_that_did_not_build_is_an_error() -> None:
    """A leg's pass means the slice built and swept; a failure is an error, not a leg."""
    report = mutation_run.MutationReport(sliced_legs()[-1].binding, "mull", 0, 0, "", error="x")
    assert mutation_run.drift_for(report, {})["status"] == "error"


def test_a_leg_that_never_swept_reports_under_its_own_name(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """A leg missing its tools fails under ``cpp-<leg>``, so the report says which leg."""
    leg = sliced_legs()[0]
    _fake_sweeps(monkeypatch, [])
    monkeypatch.setattr(mutation_cpp, "check_cpp_tools", lambda: "mull-runner-23 not in PATH")
    _stage(monkeypatch, str(leg.slice_no))
    report = run_cpp(tmp_path)
    assert report.binding == leg.binding
    assert report.error == "mull-runner-23 not in PATH"
    assert mutation_run.drift_for(report, {})["status"] == "error"


@pytest.mark.parametrize("stage", ["merges", "plain", str(CPP_SLICES + 1), "0"])
def test_a_stage_that_is_no_slice_and_no_merge_is_an_error(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, stage: str
) -> None:
    """A misspelt stage, or a slice past the last one, fails the run instead of sweeping nothing."""
    _fake_sweeps(monkeypatch, [])
    _stage(monkeypatch, stage)
    report = run_cpp(tmp_path)
    assert report.error is not None
    assert CPP_STAGE_ENV in report.error
    assert f"1 to {CPP_SLICES} or {CPP_MERGE_STAGE!r}" in report.error


def _leg_summary(commit: str, leg: CppLeg, elapsed: float) -> str:
    return json.dumps(
        {
            "commit": commit,
            "elapsed_s": {"cpp": elapsed},
            "runs": [{"binding": leg.binding, "tool": "mull"}],
        }
    )


def _elapsed_of(leg: CppLeg) -> float:
    """Give each leg a wall clock of its own, so the recorded map is checked per leg."""
    return 100.0 + len(str(leg))


def _download(legs_dir: Path, *legs: CppLeg, commit: str = _SHA) -> None:
    """Lay the legs' artifacts out the way the download does: one directory per leg."""
    for leg in legs:
        leg_dir = legs_dir / f"mutation-{leg.binding}" / commit
        leg_dir.mkdir(parents=True)
        _ = _write_leg_reports(leg_dir, leg)
        _ = (leg_dir / "summary.json").write_text(_leg_summary(commit, leg, _elapsed_of(leg)))


def _merge(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> mutation_run.MutationReport:
    """Run the merge stage over ``tmp_path / legs`` into ``tmp_path / out``."""
    _fake_sweeps(monkeypatch, [])
    _stage(monkeypatch, CPP_MERGE_STAGE)
    monkeypatch.setenv(CPP_LEGS_ENV, str(tmp_path / "legs"))
    out = tmp_path / "out"
    out.mkdir(exist_ok=True)
    return run_cpp(out)


def test_the_merge_of_the_legs_is_the_one_process_run(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The legs merged read exactly what one process sweeping the tree whole reads."""
    _download(tmp_path / "legs", *sliced_legs())
    merged = _merge(monkeypatch, tmp_path)
    assert merged.error is None
    assert merged.binding == "cpp"

    whole = tmp_path / "whole"
    whole.mkdir()
    _stage(monkeypatch, None)
    one_process = run_cpp(whole)
    assert (merged.total_mutants, merged.survived) == (
        one_process.total_mutants,
        one_process.survived,
    )
    for name in ("cpp-mull.json", "cpp-routes.json", CPP_RUNS_REPORT):
        assert (tmp_path / "out" / name).read_text() == (whole / name).read_text()
    legs = json.loads((tmp_path / "out" / "cpp-legs.json").read_text())
    assert legs == {str(leg): _elapsed_of(leg) for leg in sliced_legs()}
    runs = json.loads((tmp_path / "out" / CPP_RUNS_REPORT).read_text())
    assert runs == {"cpp/src/a.cpp": len(_ALL_MUTANTS)}
    # The report carries the census it wrote and the files it made a mutant in.
    assert merged.observed.routes == json.loads((tmp_path / "out" / "cpp-routes.json").read_text())
    assert merged.observed.routes == one_process.observed.routes
    assert (
        merged.observed.mutated_files
        == one_process.observed.mutated_files
        == {RelPath("cpp/src/a.cpp")}
    )
    assert mutation_run.drift_for(merged, {"cpp": {"baseline": {"survivors": 1}}})["status"] == "ok"


def test_the_merge_refuses_a_missing_leg(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """A slice's reports missing is the tree read in part, and a part is no verdict."""
    _download(tmp_path / "legs", *sliced_legs()[1:])
    merged = _merge(monkeypatch, tmp_path)
    missing = sliced_legs()[0]
    assert merged.error is not None
    assert f"0 copies of {missing.report_name}.json" in merged.error


def test_the_merge_refuses_a_leg_without_its_runs(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """A leg whose runs are missing leaves the weights unknowable, and is refused."""
    legs = sliced_legs()
    _download(tmp_path / "legs", *legs)
    runs = f"{legs[0].report_name}{CPP_LEG_RUNS_SUFFIX}"
    for path in (tmp_path / "legs").rglob(runs):
        path.unlink()
    merged = _merge(monkeypatch, tmp_path)
    assert merged.error is not None
    assert f"0 copies of {runs}" in merged.error


_A_MUTANT = ("files", DocumentText(_FILE), "mutants", ItemPlace(0))


@pytest.mark.parametrize(
    ("path", "refusal"),
    [
        (("files",), Prose("files is not a mapping")),
        (("files", DocumentText(_FILE)), Prose(f"files.{_FILE}.mutants is not a list")),
        *(
            ((*_A_MUTANT, field), Prose(f"files.{_FILE}.mutants.0.{field} is not a string"))
            for field in ("id", "mutatorName", "status")
        ),
        *(
            (
                (*_A_MUTANT, "location", "start", field),
                Prose(f"files.{_FILE}.mutants.0.location.start.{field} is not a whole number"),
            )
            for field in ("line", "column")
        ),
    ],
)
def test_an_elements_report_of_another_shape_is_refused_by_the_path(
    path: tuple[Step, ...], refusal: Prose
) -> None:
    """What the lane reads is held to its kind, and what it does not read is kept."""
    document = json.loads(json.dumps({**_elements(_ALL_MUTANTS, set()), "schemaVersion": "1.7"}))
    assert read_elements(document) == document
    assert refusal_of(read_elements, document, *path) == refusal


def test_the_merge_refuses_a_leg_whose_report_does_not_read(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """A report of another shape is a slice no verdict can count, and the refusal names it."""
    legs = sliced_legs()
    _download(tmp_path / "legs", *legs)
    name = f"{legs[0].report_name}.json"
    _ = next((tmp_path / "legs").rglob(name)).write_text('{"files": []}')
    merged = _merge(monkeypatch, tmp_path)
    assert merged.error == f"the {legs[0]} leg: {name}: files is not a mapping"


def test_a_sweep_whose_report_does_not_read_has_no_verdict(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The leg's own sweep reads the report Mull wrote, and refuses one of another shape."""
    name = f"{CppLeg().report_name}.json"

    def built(_cmake: Prose, _paths: mutation_cpp.LegPaths) -> Prose:
        return Prose("")

    def in_order(_binary: Path, *, cwd: Path, environment: Mapping[EnvName, EnvValue]) -> None:
        del cwd, environment

    def swept(
        _mull: Prose, paths: mutation_cpp.LegPaths, _leg: CppLeg
    ) -> tuple[Prose, tuple[MutantCount, MutantCount]]:
        _ = (paths.artifact_dir / name).write_text('{"files": []}')
        return Prose(""), (MutantCount(1), MutantCount(0))

    def counted(_sqlite: Path, _log: mutation_cpp_runs.MullLog) -> mutation_cpp_runs.FileRuns:
        return {}

    monkeypatch.setattr(mutation_cpp, "check_cpp_tools", lambda: ("cmake", "mull-runner-23"))
    monkeypatch.setattr(mutation_cpp, "cpp_sweep_directory", lambda: tmp_path / "sweep")
    monkeypatch.setattr(mutation_cpp, "build_cpp_mutation_tree", built)
    monkeypatch.setattr(mutation_cpp, "order_refusal", in_order)
    monkeypatch.setattr(mutation_cpp, "_run_cpp_lane", swept)
    monkeypatch.setattr(mutation_cpp, "leg_runs", counted)
    _stage(monkeypatch, None)
    report = run_cpp(tmp_path)
    assert report.error == f"the {CppLeg()} leg: {name}: files is not a mapping"


def test_the_merge_refuses_a_doubled_leg(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Two copies of one leg's report is a download that cannot be trusted."""
    legs = sliced_legs()
    _download(tmp_path / "legs", *legs)
    _download(tmp_path / "legs" / "again", legs[-1])
    merged = _merge(monkeypatch, tmp_path)
    assert merged.error is not None
    assert f"2 copies of {legs[-1].report_name}.json" in merged.error


def test_the_merge_refuses_a_leg_of_another_commit(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """A leg swept at another commit merges into a verdict about nothing."""
    legs = sliced_legs()
    _download(tmp_path / "legs", *legs[:-1])
    _download(tmp_path / "legs", legs[-1], commit="othersha")
    merged = _merge(monkeypatch, tmp_path)
    assert merged.error is not None
    assert "is a run at othersha, this merge is at testsha" in merged.error


def test_the_merge_refuses_a_leg_without_its_summary(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The summary carries the leg's commit and wall clock; without it the leg is not one."""
    legs = sliced_legs()
    _download(tmp_path / "legs", *legs)
    (tmp_path / "legs" / f"mutation-{legs[-1].binding}" / _SHA / "summary.json").unlink()
    merged = _merge(monkeypatch, tmp_path)
    assert merged.error is not None
    assert f"no summary of the {legs[-1]} leg" in merged.error


def test_the_merge_refuses_two_slices_carrying_one_mutant(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """A file no slice holds out is mutated by all of them, and arrives once per slice.

    The shape a file the partition never claimed takes at the merge, and the
    reason the slices state what they hold out rather than what they claim: a
    slice stating what it claims would drop that file and report the smaller
    census as a clean sweep.
    """
    legs = sliced_legs()
    _download(tmp_path / "legs", *legs)
    doubled = legs[1]
    leg_dir = tmp_path / "legs" / f"mutation-{doubled.binding}" / _SHA
    report = leg_dir / f"{doubled.report_name}.json"
    shared = _SLICE_MUTANTS[_SliceNo(1)][0]
    _ = report.write_text(json.dumps(_elements((*_leg_mutants(doubled), shared), _SURVIVORS)))
    merged = _merge(monkeypatch, tmp_path)
    assert merged.error is not None
    assert shared in merged.error
    assert "no slice held that file out" in merged.error


@pytest.mark.parametrize(
    "census", [MutantCount(len(_ALL_MUTANTS) + 1), MutantCount(len(_ALL_MUTANTS) - 1)]
)
def test_the_merge_refuses_a_union_off_the_recorded_census(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, census: MutantCount
) -> None:
    """A union off the record is a hole in the slices, or a surface the record does not follow.

    Short of the record is a slice that carried fewer files than it was
    given; past it, or short by a deliberate removal, is a surface that moved,
    and the change that moved it records the new census in the same commit.
    """
    _download(tmp_path / "legs", *sliced_legs())
    _fake_sweeps(monkeypatch, [])

    # After the fixture, which sets the census to what the fixture sweeps.
    def recorded() -> MutantCount:
        return census

    monkeypatch.setattr(mutation_cpp, "recorded_total_mutants", recorded)
    _stage(monkeypatch, CPP_MERGE_STAGE)
    monkeypatch.setenv(CPP_LEGS_ENV, str(tmp_path / "legs"))
    out = tmp_path / "out"
    out.mkdir()
    merged = run_cpp(out)
    assert merged.error is not None
    assert f"union to {len(_ALL_MUTANTS)} mutants, where the record holds {census}" in merged.error


def test_a_unioned_report_carries_the_score_of_its_own_mutants() -> None:
    """A union produces a report no sweep did, so the score must follow the union.

    Mull writes the score of the sweep behind each input, and the field is
    what the Elements viewer renders: each slice scored its own share of the
    surface, and carrying the first input's score forward states a number
    nothing measured.
    """
    # One slice killed its only mutant, the other let its own live.
    one = _ident(BOOL_CALL_MUTATOR, ColumnNumber(91))
    other = _ident(BOOL_CALL_MUTATOR, ColumnNumber(92))
    first = {**_elements((one,), set()), "mutationScore": 100.0}
    second = {**_elements((other,), {other}), "mutationScore": 0.0}
    unioned = union_slices([first, second])
    assert not isinstance(unioned, str)
    assert elements_counts(unioned) == (2, 1)
    assert unioned["mutationScore"] == 50.0


def test_the_merge_needs_the_legs_directory(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The merge stage without a legs directory is a misconfigured job, and says so."""
    _fake_sweeps(monkeypatch, [])
    _stage(monkeypatch, CPP_MERGE_STAGE)
    monkeypatch.delenv(CPP_LEGS_ENV, raising=False)
    merged = run_cpp(tmp_path)
    assert merged.error is not None
    assert CPP_LEGS_ENV in merged.error


@pytest.mark.parametrize("run", ["whole", "merge"])
def test_the_lane_refuses_a_pointer_call_on_a_message_line(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, run: Literal["whole", "merge"]
) -> None:
    """The census of the whole tree and the union of the legs are both held to the rule.

    The reports are written all the same, so the refused census can be read.
    """
    _download(tmp_path / "legs", *sliced_legs())
    _fake_sweeps(monkeypatch, [])
    monkeypatch.setattr(mutation_cpp, "_repo_line", _message_line)
    _stage(monkeypatch, CPP_MERGE_STAGE if run == "merge" else None)
    monkeypatch.setenv(CPP_LEGS_ENV, str(tmp_path / "legs"))
    out = tmp_path / "out"
    out.mkdir()
    report = run_cpp(out)
    refusal = (
        f"{POINTER_CALL_MUTATOR} mutants on lines reading an exception's message, which "
        + "never answers null: cpp/src/a.cpp:1"
    )
    assert report.error == refusal
    assert (out / "cpp.raw.txt").read_text().endswith(f"{refusal}\n")
    assert (out / "cpp-mull.json").is_file()
    verdict = mutation_run.drift_for(report, {"cpp": {"baseline": {"survivors": 1}}})
    assert verdict["status"] == "error"


def test_every_census_rule_broken_is_a_line_of_the_error(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The three rules are held together: each one broken is its own line of the error.

    The pointer-call rule on the source line, the bool-call twin on the
    mutants' starts and the identifier on their names, in that order, and the
    reports are written all the same.
    """
    _fake_sweeps(monkeypatch, [], broken=True)
    monkeypatch.setattr(mutation_cpp, "_repo_line", _message_line)
    _stage(monkeypatch, None)
    report = run_cpp(tmp_path)
    site = f"cpp/src/a.cpp:1:{_column_of(_BOOL_CALL)}"
    refusals = [
        f"{POINTER_CALL_MUTATOR} mutants on lines reading an exception's message, which "
        + "never answers null: cpp/src/a.cpp:1",
        f"1 {BOOL_CALL_MUTATOR} sites with no {SCALAR_CALL_MUTATOR} twin, each a bool-returning "
        + f"call tested for one answer only: {site}",
        "1 identifiers with no seventh part, the plugin built without its unique identifiers: "
        + f"{BOOL_CALL_MUTATOR}:{site}:1:{_column_of(_BOOL_CALL)}",
    ]
    assert report.error == "\n".join(refusals)
    assert (tmp_path / "cpp.raw.txt").read_text().endswith("\n".join(refusals) + "\n")
    assert (tmp_path / "cpp-mull.json").is_file()
    assert (
        mutation_run.drift_for(report, {"cpp": {"baseline": {"survivors": 1}}})["status"] == "error"
    )
