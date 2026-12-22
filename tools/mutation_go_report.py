# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""What a gremlins run found, read from the JSON report it writes.

gremlins prints its verdicts for a person and writes them as JSON for a
program, so the Go lane names each run a report (``--output``) and takes every
figure from it: the counts, the survivors, and a dry run's census of the
package.

Nothing is read from a report unless its schema is the one this module reads,
it says that the unmutated tests passed, each status it gives is one this
module knows, and the mutants it lists add up to the counts it states.  A
sweep is also refused where gremlins skipped a mutant, reached no verdict on
one or saw a kill that did not repeat (``no_verdict``).
"""

from __future__ import annotations

import collections
import json
from typing import (
    TYPE_CHECKING,
    Literal,
    NamedTuple,
    NewType,
    NotRequired,
    TypedDict,
    cast,
    get_args,
)

from tools.mutation_report import MutantCount

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from pathlib import Path

    from tools.mutation_report import SurvivorKey

# The package gremlins sweeps, repository-relative.
GO_PACKAGE = "go/aletheia"

# A file of the package as gremlins names it, relative to the package.
PackageFile = NewType("PackageFile", str)

# A one-based line of a file, and the text of one.
LineNumber = NewType("LineNumber", int)
SourceLine = NewType("SourceLine", str)

# A mutator as a report names it, ``CONDITIONALS_NEGATION``.
MutatorName = NewType("MutatorName", str)

# The version of a report's format.
SchemaVersion = NewType("SchemaVersion", int)
REPORT_SCHEMA = SchemaVersion(1)

# What became of a mutant.  ``RUNNABLE`` is a dry run's, which tests none.
GremlinsStatus = Literal[
    "KILLED",
    "LIVED",
    "NOT COVERED",
    "TIMED OUT",
    "RUN TIMED OUT",
    "NOT VIABLE",
    "SKIPPED",
    "ERRORED",
    "FLAKY",
    "RUNNABLE",
]

# The counts a report states: every mutant it lists, then those of each status.
CountName = Literal[
    "mutants_total",
    "mutants_killed",
    "mutants_lived",
    "mutants_not_covered",
    "mutants_timed_out",
    "mutants_run_timed_out",
    "mutants_not_viable",
    "mutants_skipped",
    "mutants_errored",
    "mutants_flaky",
    "mutants_runnable",
]
_COUNT_NAMES: tuple[CountName, ...] = get_args(CountName)

# The statuses no figure of the record counts, each of which refuses the sweep.
_NO_VERDICT: frozenset[GremlinsStatus] = frozenset({"SKIPPED", "ERRORED", "FLAKY", "RUNNABLE"})


class _Mutation(TypedDict):
    """The part of a report's mutant this module reads and the merge writes."""

    type: MutatorName
    status: GremlinsStatus
    line: LineNumber
    # The source line the mutant rewrites, given once its tests ran.
    original: NotRequired[SourceLine]


class _MutatedFile(TypedDict):
    file_name: PackageFile
    mutations: list[_Mutation]


class _Counts(TypedDict):
    mutants_total: MutantCount
    mutants_killed: MutantCount
    mutants_lived: MutantCount
    mutants_not_covered: MutantCount
    mutants_timed_out: MutantCount
    mutants_run_timed_out: MutantCount
    mutants_not_viable: MutantCount
    mutants_skipped: MutantCount
    mutants_errored: MutantCount
    mutants_flaky: MutantCount
    mutants_runnable: MutantCount


class GremlinsReport(_Counts):
    """The part of a report this module reads and the merge writes."""

    schema_version: SchemaVersion
    # Whether gremlins saw the unmutated tests pass before it mutated a line.
    baseline_verified: bool
    files: list[_MutatedFile]


class GoMutant(NamedTuple):
    """One mutant of a report: where it is, what became of it, and the line it rewrites."""

    file: PackageFile
    line: LineNumber
    mutator: MutatorName
    status: GremlinsStatus
    text: SourceLine = SourceLine("")


type GoMutants = tuple[GoMutant, ...]


def read_gremlins_report(path: Path) -> GoMutants | Prose:
    """Read the mutants of the report at ``path``, or say why nothing can be read from it.

    gremlins writes its report as it ends, so a missing one is a run that
    failed.
    """
    try:
        report = cast("GremlinsReport", json.loads(path.read_text(encoding="utf-8")))
    except (OSError, ValueError) as exc:
        return Prose(f"{path.name} does not read as a gremlins report: {exc}")
    schema = report.get("schema_version")
    if schema != REPORT_SCHEMA:
        return Prose(f"{path.name} is of schema {schema}, and the lane reads {REPORT_SCHEMA}")
    if not report.get("baseline_verified"):
        return Prose(f"{path.name} does not say that the unmutated tests passed")
    mutants = tuple(
        GoMutant(
            file["file_name"],
            mutation["line"],
            mutation["type"],
            mutation["status"],
            mutation.get("original", SourceLine("")),
        )
        for file in report["files"]
        for mutation in file["mutations"]
    )
    unknown = sorted({mutant.status for mutant in mutants} - set(get_args(GremlinsStatus)))
    if unknown:
        return Prose(f"{path.name} gives a status the lane does not know: {', '.join(unknown)}")
    listed = _counts(mutants)
    wrong = [
        f"{name} is {report[name]}, and it lists {listed[name]}"
        for name in _COUNT_NAMES
        if report[name] != listed[name]
    ]
    if wrong:
        return Prose(f"{path.name} does not add up: {'; '.join(wrong)}")
    return mutants


def _counts(mutants: GoMutants) -> _Counts:
    """Count the mutants as a report states its counts."""
    of = collections.Counter(mutant.status for mutant in mutants)
    return {
        "mutants_total": MutantCount(len(mutants)),
        "mutants_killed": MutantCount(of["KILLED"]),
        "mutants_lived": MutantCount(of["LIVED"]),
        "mutants_not_covered": MutantCount(of["NOT COVERED"]),
        "mutants_timed_out": MutantCount(of["TIMED OUT"]),
        "mutants_run_timed_out": MutantCount(of["RUN TIMED OUT"]),
        "mutants_not_viable": MutantCount(of["NOT VIABLE"]),
        "mutants_skipped": MutantCount(of["SKIPPED"]),
        "mutants_errored": MutantCount(of["ERRORED"]),
        "mutants_flaky": MutantCount(of["FLAKY"]),
        "mutants_runnable": MutantCount(of["RUNNABLE"]),
    }


def spell_gremlins_report(mutants: GoMutants) -> GremlinsReport:
    """Spell ``mutants`` as the report of one run that found them, which the merge writes."""
    files: dict[PackageFile, list[_Mutation]] = {}
    for mutant in mutants:
        files.setdefault(mutant.file, []).append(
            {
                "type": mutant.mutator,
                "status": mutant.status,
                "line": mutant.line,
                "original": mutant.text,
            }
        )
    return {
        "schema_version": REPORT_SCHEMA,
        "baseline_verified": True,
        "files": [{"file_name": name, "mutations": made} for name, made in files.items()],
        **_counts(mutants),
    }


def no_verdict(mutants: GoMutants) -> Prose | None:
    """Name the mutants of a sweep that no figure of the record counts, or None without one.

    A mutant is skipped where a ``//nomutant`` comment suppresses it, errored
    where its test run ended with no failing test to name, on a signal among
    others, and flaky where a kill did not repeat.  None of them is a verdict
    a record can carry: a suppressed mutant is a survivor nobody counts, and
    the others say something of the run and nothing of the tests.
    """
    refused = [
        f"{mutant.status} {mutant.mutator} at {mutant.file}:{mutant.line}"
        for mutant in mutants
        if mutant.status in _NO_VERDICT
    ]
    if not refused:
        return None
    return Prose(f"gremlins gave no verdict on {'; '.join(refused)}")


def survivor_rows(mutants: GoMutants) -> collections.Counter[SurvivorKey]:
    """Key a sweep's survivors as the ledger does: mutator, file and the text of the line."""
    return collections.Counter(
        (mutant.mutator, f"{GO_PACKAGE}/{mutant.file}", mutant.text.strip())
        for mutant in mutants
        if mutant.status == "LIVED"
    )
