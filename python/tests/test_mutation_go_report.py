# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The Go lane's reading of the JSON report gremlins writes.

A report is read whole or not at all: one that is missing, of another schema,
of a run whose unmutated tests were not seen to pass, with a status the lane
does not know or with counts its mutants do not add up to gives a refusal that
says so.  A sweep's report is also refused over a mutant no figure of the
record counts, and the refusal names each.
"""

from __future__ import annotations

import json
import re
from typing import TYPE_CHECKING, Final, NewType, get_args

import pytest

from tools.mutation_go_report import (
    CountName,
    GoMutant,
    GoMutants,
    GremlinsStatus,
    PackageFile,
    no_verdict,
    read_gremlins_report,
    spell_gremlins_report,
    survivor_rows,
)
from tools.mutation_report import LineNumber, MutatorName, SourceLine

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.common_types import Prose

# A report's text, as gremlins or the merge writes it.
_ReportText = NewType("_ReportText", str)

# What gremlins v0.10.0 wrote of two mutants, one tested and one a dry run
# would list, with the keys the lane does not read left in.
_AS_WRITTEN: Final = _ReportText("""{
 "schema_version": 1,
 "go_module": "example.com/m",
 "test_efficacy": 100,
 "mutants_total": 2,
 "mutants_killed": 0,
 "mutants_lived": 1,
 "mutants_not_viable": 0,
 "mutants_not_covered": 0,
 "mutants_timed_out": 0,
 "mutants_run_timed_out": 0,
 "mutants_errored": 0,
 "mutants_flaky": 0,
 "mutants_skipped": 0,
 "mutants_runnable": 1,
 "baseline_verified": true,
 "files": [
  {
   "file_name": "mock.go",
   "mutations": [
    {
     "id": "aletheia/mock.go:RespondParseDBC:CONDITIONALS_NEGATION#1",
     "function": "RespondParseDBC",
     "type": "CONDITIONALS_NEGATION",
     "status": "LIVED",
     "original": "\\tif err != nil {",
     "mutated": "\\tif err == nil {",
     "elapsed": 4.15,
     "line": 68,
     "column": 9
    },
    {
     "id": "aletheia/mock.go:RespondParseDBC:INVERT_LOGICAL#1",
     "type": "INVERT_LOGICAL",
     "status": "RUNNABLE",
     "line": 71,
     "column": 4
    }
   ]
  }
 ]
}
""")


def _mutant(status: GremlinsStatus, line: LineNumber) -> GoMutant:
    """Build a mutant of ``client.go`` with that status."""
    return GoMutant(
        PackageFile("client.go"),
        line,
        MutatorName("INVERT_LOGICAL"),
        status,
        SourceLine("\tif a && b {"),
    )


# Every status a mutant can have, and one mutant of each on a line of its own.
_STATUSES: Final[tuple[GremlinsStatus, ...]] = get_args(GremlinsStatus)
_ONE_OF_EACH: Final[GoMutants] = tuple(
    _mutant(status, LineNumber(line)) for line, status in enumerate(_STATUSES, 1)
)


def _written(tmp_path: Path, text: _ReportText) -> Path:
    """Write a report's text where the lane would read it."""
    path = tmp_path / "go-gremlins.json"
    _ = path.write_text(text, encoding="utf-8")
    return path


def test_a_report_as_gremlins_writes_it_is_read_whole(tmp_path: Path) -> None:
    """Every mutant is read with its file, line, mutator, status and source line."""
    assert read_gremlins_report(_written(tmp_path, _AS_WRITTEN)) == (
        GoMutant(
            PackageFile("mock.go"),
            LineNumber(68),
            MutatorName("CONDITIONALS_NEGATION"),
            "LIVED",
            SourceLine("\tif err != nil {"),
        ),
        GoMutant(PackageFile("mock.go"), LineNumber(71), MutatorName("INVERT_LOGICAL"), "RUNNABLE"),
    )


def test_a_report_of_no_mutant_reads_as_none(tmp_path: Path) -> None:
    """The report of a run that made no mutant is read, and holds nothing."""
    text = _ReportText(json.dumps(spell_gremlins_report(())))
    assert read_gremlins_report(_written(tmp_path, text)) == ()


def test_what_the_merge_writes_reads_back_as_the_same_mutants(tmp_path: Path) -> None:
    """A report spelled from mutants of every status and two files gives those mutants."""
    other = _mutant("LIVED", LineNumber(3))._replace(file=PackageFile("yaml.go"))
    mutants = (*_ONE_OF_EACH, other)
    text = _ReportText(json.dumps(spell_gremlins_report(mutants)))
    assert read_gremlins_report(_written(tmp_path, text)) == mutants


def test_a_report_that_is_not_there_is_refused(tmp_path: Path) -> None:
    """A run that failed wrote no report."""
    path = tmp_path / "go-gremlins.json"
    assert read_gremlins_report(path) == (
        "go-gremlins.json does not read as a gremlins report: "
        + f"[Errno 2] No such file or directory: '{path}'"
    )


def test_a_report_cut_short_is_refused(tmp_path: Path) -> None:
    """A text that is no JSON is refused with where it stops."""
    assert read_gremlins_report(_written(tmp_path, _ReportText('{"files": ['))) == (
        "go-gremlins.json does not read as a gremlins report: "
        + "Expecting value: line 1 column 12 (char 11)"
    )


@pytest.mark.parametrize(
    ("version", "said"),
    [
        (_ReportText('"schema_version": 2,'), "2"),
        (_ReportText('"schema": 1,'), "None"),
    ],
    ids=["another", "none"],
)
def test_a_report_of_another_schema_is_refused(
    tmp_path: Path, version: _ReportText, said: Prose
) -> None:
    """A schema the lane was not written for is refused by its number, or by its absence."""
    text = _ReportText(str(_AS_WRITTEN).replace('"schema_version": 1,', version))
    assert read_gremlins_report(_written(tmp_path, text)) == (
        f"go-gremlins.json is of schema {said}, and the lane reads 1"
    )


@pytest.mark.parametrize("said", [_ReportText(""), _ReportText(' "baseline_verified": false,\n')])
def test_a_report_of_a_baseline_not_seen_to_pass_is_refused(
    tmp_path: Path, said: _ReportText
) -> None:
    """Over tests that already fail every mutant reads as killed, so the report must say so."""
    text = _ReportText(re.sub(' "baseline_verified": true,\n', said, _AS_WRITTEN))
    assert text != _AS_WRITTEN
    assert read_gremlins_report(_written(tmp_path, text)) == (
        "go-gremlins.json does not say that the unmutated tests passed"
    )


def test_a_status_the_lane_does_not_know_is_refused(tmp_path: Path) -> None:
    """Each status that is none of the lane's is named, once."""
    text = _ReportText(str(_AS_WRITTEN).replace("LIVED", "PAUSED").replace("RUNNABLE", "MOOT"))
    assert read_gremlins_report(_written(tmp_path, text)) == (
        "go-gremlins.json gives a status the lane does not know: MOOT, PAUSED"
    )


@pytest.mark.parametrize("name", get_args(CountName))
def test_a_count_its_mutants_do_not_add_up_to_is_refused(tmp_path: Path, name: CountName) -> None:
    """Each count a report states is held to the mutants it lists."""
    report = spell_gremlins_report(_ONE_OF_EACH)
    listed = report[name]
    text = _ReportText(json.dumps({**report, name: listed + 1}))
    assert read_gremlins_report(_written(tmp_path, text)) == (
        f"go-gremlins.json does not add up: {name} is {listed + 1}, and it lists {listed}"
    )


def test_every_count_that_does_not_add_up_is_named(tmp_path: Path) -> None:
    """Two wrong counts are two parts of one refusal."""
    text = _ReportText(
        str(_AS_WRITTEN)
        .replace('"mutants_killed": 0', '"mutants_killed": 1')
        .replace('"mutants_lived": 1', '"mutants_lived": 0')
    )
    assert read_gremlins_report(_written(tmp_path, text)) == (
        "go-gremlins.json does not add up: mutants_killed is 1, and it lists 0; "
        + "mutants_lived is 0, and it lists 1"
    )


def test_each_mutant_the_tests_did_not_judge_is_named() -> None:
    """A suppressed mutant, one that errored, a flaky kill and an untried one give no verdict."""
    assert no_verdict(_ONE_OF_EACH) == (
        "gremlins gave no verdict on SKIPPED INVERT_LOGICAL at client.go:7; "
        + "ERRORED INVERT_LOGICAL at client.go:8; FLAKY INVERT_LOGICAL at client.go:9; "
        + "RUNNABLE INVERT_LOGICAL at client.go:10"
    )


def test_a_sweep_that_judged_every_mutant_is_named_nothing() -> None:
    """A mutant killed, lived, not covered, timed out or not viable is one with a verdict."""
    judged = tuple(
        mutant
        for mutant in _ONE_OF_EACH
        if mutant.status not in {"SKIPPED", "ERRORED", "FLAKY", "RUNNABLE"}
    )
    assert no_verdict(judged) is None


def test_survivors_are_keyed_on_their_source_lines() -> None:
    """Each survivor counts under its mutator, repository path and stripped line, no other does."""
    mutants = (*_ONE_OF_EACH, _mutant("LIVED", LineNumber(90)))
    assert survivor_rows(mutants) == {("INVERT_LOGICAL", "go/aletheia/client.go", "if a && b {"): 2}
