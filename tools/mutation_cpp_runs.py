# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""What the C++ sweep spends on each file, counted in runs of the unmutated suite.

The tree's slices are cut on these.  A mutant's run, as Mull's SQLite report
records it, is divided by the leg's unmutated run, which Mull prints as its
baseline, so the figure holds across the CI runners a leg draws, which differ
in speed.  The figure does not carry to another host, whose sweep reads other
figures.  Each leg writes its own figures beside its reports; the merge sums
the legs into ``cpp-runs.json``, the file the recorded weights are re-taken
from, and prints how far the recorded weights have drifted from it.
"""

from __future__ import annotations

import contextlib
import json
import re
import sqlite3
from typing import TYPE_CHECKING, NewType, cast

from tools.mutation_cpp_config import recorded_runs
from tools.mutation_cpp_elements import MullPath, repo_relative
from tools.mutation_cpp_slices import FileRuns, Slice, SuiteRuns, partition, slice_domain
from tools.mutation_report import REPO_ROOT

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Sequence
    from pathlib import Path

    from tools._common import RelPath
    from tools.mutation_cpp_legs import CppLeg

# What mull-runner-23 printed while it swept one leg, and a duration as it
# prints one: 6ms, 10.71s or 12m23.3s.
MullLog = NewType("MullLog", str)
MullDuration = NewType("MullDuration", str)

# Seconds one run of the test binary took, as Mull reports it.
RunSeconds = NewType("RunSeconds", float)

# Milliseconds one mutant's run took, as Mull's SQLite report holds it.
RunMilliseconds = NewType("RunMilliseconds", int)

# Beside a leg's three Mull reports, the suite runs its mutants cost by file,
# which the leg writes and the merge copies with the reports.
CPP_LEG_RUNS_SUFFIX = ".runs.json"

# The merge's sum of the legs' figures, beside ``cpp.json``: what the recorded
# weights are re-taken from (docs/operations/MUTATION.md).
CPP_RUNS_REPORT = "cpp-runs.json"

# The unmutated run Mull times before it runs a mutant, and the bar that ends
# it, which may follow other progress lines.
_BASELINE = re.compile(
    r"\[info\] Baseline run \(threads: \d+\)\n[\s\S]*?\] 1/1\. Finished in (\S+)"
)
_DURATION = re.compile(r"(?:(\d+)m(?=\d))?(\d+(?:\.\d+)?)(ms|s)")


def mull_seconds(text: MullDuration) -> RunSeconds | None:
    """Read a duration Mull printed, or None where it is not one of Mull's three shapes."""
    shape = _DURATION.fullmatch(text)
    if shape is None:
        return None
    minutes, value, unit = shape.groups()
    return RunSeconds(int(minutes or 0) * 60 + float(value) / (1000 if unit == "ms" else 1))


def baseline_seconds(log: MullLog) -> RunSeconds | None:
    """Read how long the leg's unmutated run took, or None where the log has no baseline."""
    found = _BASELINE.search(log)
    return None if found is None else mull_seconds(MullDuration(found.group(1)))


def leg_runs(sqlite_path: Path, log: MullLog) -> FileRuns | Prose:
    """Count the suite runs a leg's mutants cost by file, or say why they cannot be counted.

    A path is made repository-relative at its ``cpp/`` component, as the
    survivor rows are.
    """
    if not sqlite_path.is_file():
        return Prose(f"mull-runner-23 wrote no {sqlite_path.name}, so its mutants have no weight")
    baseline = baseline_seconds(log)
    if not baseline:
        return Prose("mull-runner-23 printed no baseline run, so the leg's mutants have no weight")
    runs: FileRuns = {}
    with contextlib.closing(sqlite3.connect(sqlite_path)) as conn:
        mutants: list[tuple[MullPath, RunMilliseconds]] = conn.execute(
            "SELECT filename, duration FROM mutant"
        ).fetchall()
    for site, duration in mutants:
        _add(runs, repo_relative(site), SuiteRuns(duration / 1000 / baseline))
    return dict(sorted(runs.items()))


def _add(into: FileRuns, path: RelPath, runs: SuiteRuns) -> None:
    """Add a file's runs to the figures."""
    into[path] = SuiteRuns(into.get(path, 0.0) + runs)


def lane_runs(artifact_dir: Path, legs: Sequence[CppLeg]) -> FileRuns:
    """Sum the legs' figures by file, to the tenth of a run the record keeps."""
    sums: FileRuns = {}
    for leg in legs:
        path = artifact_dir / f"{leg.report_name}{CPP_LEG_RUNS_SUFFIX}"
        figures = cast("FileRuns", json.loads(path.read_text(encoding="utf-8")))
        for file, runs in figures.items():
            _add(sums, file, runs)
    return {path: SuiteRuns(round(value, 1)) for path, value in sorted(sums.items())}


def _heaviest(slices: Sequence[Slice], observed: FileRuns) -> SuiteRuns:
    """Cost the slices with the runs just measured and name the heaviest."""
    return SuiteRuns(max(sum(observed.get(path, 0.0) for path in claimed) for claimed in slices))


def weight_drift(observed: FileRuns) -> Prose:
    """Say how far the recorded weights have drifted from the surface they balance.

    The slices are cut on the recorded figures, and the surface grows without
    anything refusing, so the cut goes stale quietly.  This is the number the
    scheduled review of the weights reads: what the heaviest slice costs under
    the recorded cut, run over the sweep just measured, against what it costs
    under the partition cut on this sweep's own figures.  An equal share is
    not the comparison: one file can outweigh a share, and no cut goes below
    the heaviest file, so a record that still cuts as well as the figures
    allow reads as no drift.
    """
    domain = slice_domain(REPO_ROOT, REPO_ROOT / "cpp" / "mull.yml")
    recorded = recorded_runs()
    if not recorded:
        return Prose("weights: none recorded, so the slices are cut on nothing\n")
    recorded_cut = _heaviest(partition(domain, recorded), observed)
    own_cut = _heaviest(partition(domain, observed), observed)
    total = sum(observed.get(path, 0.0) for path in domain)
    over = 100 * (recorded_cut / own_cut - 1) if own_cut else 0.0
    drift = f"weights: the heaviest slice costs {recorded_cut:.1f} of {total:.1f} suite runs"
    drift += f" under the recorded cut, {own_cut:.1f} under a cut on this run's own figures,"
    drift += f" {over:.1f}% over\n"
    unrecorded = sorted(set(observed) - set(recorded))
    if unrecorded:
        drift += f"weights: {len(unrecorded)} file(s) cost runs the record"
        drift += " does not count: " + ", ".join(unrecorded) + "\n"
    return Prose(drift)
