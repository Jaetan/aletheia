# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests for ``tools.mutation_run``'s survivor ledger.

The C++ baseline records every survivor by mutator, file and source-line
text; the drift gate refuses a survivor the ledger does not name even when
the count is unchanged, and refuses a ledger row that no longer survives as a
stale record, as it does a lower count.
"""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import pytest

from tools import mutation_report, mutation_run
from tools._common import RelPath
from tools._documents import DocumentShapeError
from tools.mutation_cpp import cpp_survivor_rows, elements_survivor_rows
from tools.mutation_cpp_legs import CPP_ELEMENTS_REPORT
from tools.mutation_drift import ledger_to_rows, rows_to_ledger
from tools.mutation_report import (
    Baseline,
    BindingSpec,
    DriftEntry,
    LedgerRow,
    MutantCount,
    MutationReport,
    MutatorName,
    RowText,
    SourceLine,
    SurvivorKey,
)

if TYPE_CHECKING:
    from pathlib import Path

_ROW: LedgerRow = {
    "mutator": MutatorName("cxx_replace_scalar_call"),
    "file": RelPath("cpp/src/client.cpp"),
    "text": RowText("if (!diags_.empty())"),
    "count": MutantCount(1),
}


def _bindings(ledger: list[LedgerRow] | None) -> dict[str, BindingSpec]:
    baseline: Baseline = {"survivors": 1}
    if ledger is not None:
        baseline["survivors_ledger"] = ledger
    return {"cpp": {"tool": "mull", "baseline": baseline}}


def _drift(
    rows: dict[SurvivorKey, MutantCount] | None, ledger: list[LedgerRow] | None
) -> DriftEntry:
    survived = 0 if rows is None else sum(rows.values())
    return mutation_run.drift_for(
        MutationReport("cpp", "mull", 10, survived, ""), _bindings(ledger), rows
    )


def test_elements_rows_count_survivors_by_identity() -> None:
    """Survivors are keyed by mutator, cpp-relative file and stripped line text."""
    report = {
        "files": {
            "/abs/cpp/src/a.cpp": {
                "mutants": [
                    {"status": "Survived", "mutatorName": "m", "location": {"start": {"line": 3}}},
                    {"status": "Survived", "mutatorName": "m", "location": {"start": {"line": 3}}},
                    {"status": "Killed", "mutatorName": "m", "location": {"start": {"line": 3}}},
                    {"status": "Survived", "mutatorName": "n", "location": {"start": {"line": 4}}},
                ]
            }
        }
    }
    lines = {3: SourceLine("    x = y;   "), 4: SourceLine("z")}
    rows = elements_survivor_rows(report, lambda _file, line: lines[line])
    assert rows == {
        SurvivorKey(MutatorName("m"), RelPath("cpp/src/a.cpp"), RowText("x = y;")): MutantCount(2),
        SurvivorKey(MutatorName("n"), RelPath("cpp/src/a.cpp"), RowText("z")): MutantCount(1),
    }


def test_a_written_report_reads_each_survivors_line_from_the_tree(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The lane keys a survivor by its line's text, read from the repository's own file."""
    source = tmp_path / "cpp/src/a.cpp"
    source.parent.mkdir(parents=True)
    _ = source.write_text("first\n    second;  \nthird\n", encoding="utf-8")
    start = {"line": 2, "column": 5}
    survivor = {"id": "1", "status": "Survived", "mutatorName": "m", "location": {"start": start}}
    report = {"files": {"/ci/tree/cpp/src/a.cpp": {"mutants": [survivor]}}}
    _ = (tmp_path / CPP_ELEMENTS_REPORT).write_text(json.dumps(report), encoding="utf-8")
    monkeypatch.setattr(mutation_report, "REPO_ROOT", tmp_path)
    assert cpp_survivor_rows(tmp_path) == {
        SurvivorKey(MutatorName("m"), RelPath("cpp/src/a.cpp"), RowText("second;")): MutantCount(1)
    }


def test_a_written_report_of_another_shape_gives_no_rows_but_a_refusal(tmp_path: Path) -> None:
    """A survivor without its identifier is not keyed on what is left of it."""
    survivor = {"status": "Survived", "mutatorName": "m", "location": {"start": {"line": 2}}}
    report = {"files": {"a.cpp": {"mutants": [survivor]}}}
    _ = (tmp_path / CPP_ELEMENTS_REPORT).write_text(json.dumps(report), encoding="utf-8")
    with pytest.raises(
        DocumentShapeError, match=r"^files\.a\.cpp\.mutants\.0\.id is not a string$"
    ):
        _ = cpp_survivor_rows(tmp_path)


def test_ledger_round_trips_through_rows() -> None:
    """The ledger's row shape and the runner's rows carry the same information."""
    rows = {
        SurvivorKey(MutatorName("m"), RelPath("cpp/src/a.cpp"), RowText("x")): MutantCount(2),
        SurvivorKey(MutatorName("n"), RelPath("cpp/src/b.cpp"), RowText("y")): MutantCount(1),
    }
    assert ledger_to_rows(rows_to_ledger(rows)) == rows


def test_recorded_survivors_pass() -> None:
    """A run whose survivors are exactly the ledger's rows is ok."""
    entry = _drift(
        {
            SurvivorKey(
                MutatorName("cxx_replace_scalar_call"),
                RelPath("cpp/src/client.cpp"),
                RowText("if (!diags_.empty())"),
            ): MutantCount(1)
        },
        [_ROW],
    )
    assert entry["status"] == "ok"
    assert "stale_ledger" not in entry


def test_a_traded_survivor_is_a_regression_at_equal_count() -> None:
    """A survivor the ledger does not name fails the lane, the count unchanged."""
    entry = _drift(
        {
            SurvivorKey(
                MutatorName("cxx_gt_to_ge"), RelPath("cpp/src/client.cpp"), RowText("if (a > b)")
            ): MutantCount(1)
        },
        [_ROW],
    )
    assert entry["status"] == "regression"
    assert entry.get("unrecorded_survivors") == [
        {"mutator": "cxx_gt_to_ge", "file": "cpp/src/client.cpp", "text": "if (a > b)", "count": 1}
    ]
    assert entry.get("stale_ledger") == [_ROW]


def test_a_vanished_survivor_is_a_stale_record_and_fails() -> None:
    """A ledger row that no longer survives fails the lane until the change deletes it."""
    entry = _drift({}, [_ROW])
    assert entry["status"] == "stale"
    assert entry.get("stale_ledger") == [_ROW]


def test_a_stale_row_at_an_unchanged_count_fails() -> None:
    """The row is the claim: a survivor traded for a recorded one leaves the old row stale."""
    rows = {
        SurvivorKey(
            MutatorName("cxx_replace_scalar_call"),
            RelPath("cpp/src/client.cpp"),
            RowText("if (!diags_.empty())"),
        ): MutantCount(1)
    }
    ledger: list[LedgerRow] = [_ROW, {**_ROW, "text": RowText("a line that no longer survives")}]
    entry = mutation_run.drift_for(
        MutationReport("cpp", "mull", 10, 1, ""),
        {"cpp": {"tool": "mull", "baseline": {"survivors": 1, "survivors_ledger": ledger}}},
        rows,
    )
    assert entry["status"] == "stale"
    assert entry.get("stale_ledger") == [ledger[1]]


def test_without_a_ledger_the_count_alone_decides() -> None:
    """A baseline with no ledger gates on the count, as before."""
    entry = _drift(
        {
            SurvivorKey(
                MutatorName("cxx_gt_to_ge"), RelPath("cpp/src/client.cpp"), RowText("if (a > b)")
            ): MutantCount(1)
        },
        None,
    )
    assert entry["status"] == "ok"
