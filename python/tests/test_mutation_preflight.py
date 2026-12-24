# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The witness's preflight names every test mutmut's copy does not run as the tree does.

``tools/mutation_witness.py`` runs the lane's selection from ``python/`` and
holds mutmut's stats run, which runs it from mutmut's copy, to what it gave.
These tests hold each piece: the plugin's report hooks write a line per outcome
to the file the variable names, and nothing while it names none; while it names
one, a run goes on past a failure though its words say to stop, and past a module
that pytest cannot import; the record reads
back as the run's outcomes; the comparison names each failure, each skip in the
copy alone, and each run that saw no test or exited other than 0; the words are
mutmut's stats words and the lane's settings, less any stop at the first failure;
a run starts pytest from its folder, under a pytest root of its own; and the
wrapper runs the tree before mutmut's stats run, records what that run's tests
did, and stops mutmut on a finding.
"""

from __future__ import annotations

import os
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType

import pytest
from _repo_root import REPO_ROOT

from tools import mutation_witness
from tools._common import CommandWord, EnvValue
from tools.mutation_witness import (
    OUTCOMES_FILE_ENV,
    PREFLIGHT_FILE,
    Finding,
    Outcomes,
    RunExit,
    SkipReason,
    TestId,
    lane_selection,
    preflight_findings,
    preflighted,
    pytest_collectreport,
    pytest_configure,
    pytest_runtest_logreport,
    read_outcomes,
    run_selection,
)

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Sequence

_PASSES = TestId("tests/test_a.py::test_passes")
_FAILS = TestId("tests/test_a.py::test_fails")
_SKIPS = TestId("tests/test_a.py::test_skips")
_WHOLE = TestId("tests/test_whole.py")
_NO_LIBRARY = SkipReason("Skipped: no library")


def test_each_outcome_is_recorded_only_while_a_file_is_named(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A test's call, a failed or skipped phase, a skipped module: a line each, while named."""
    record = tmp_path / "copy.outcomes"
    reports = [
        pytest.TestReport(_PASSES, ("t", 1, "t"), {}, "passed", None, "setup"),
        pytest.TestReport(_PASSES, ("t", 1, "t"), {}, "passed", None, "call"),
        pytest.TestReport(_PASSES, ("t", 1, "t"), {}, "passed", None, "teardown"),
        pytest.TestReport(_FAILS, ("t", 2, "t"), {}, "failed", "boom", "setup"),
        pytest.TestReport(
            _SKIPS, ("t", 3, "t"), {}, "skipped", ("t", 3, "Skipped: no\nlibrary"), "call"
        ),
        pytest.TestReport(_SKIPS, ("t", 3, "t"), {}, "skipped", "not a tuple", "call"),
    ]
    collected = [
        pytest.CollectReport(_WHOLE, "skipped", ("t", 2, "Skipped: whole"), []),
        pytest.CollectReport(_PASSES, "passed", None, []),
    ]
    for unnamed in (None, ""):
        if unnamed is None:
            monkeypatch.delenv(OUTCOMES_FILE_ENV, raising=False)
        else:
            monkeypatch.setenv(OUTCOMES_FILE_ENV, unnamed)
        for report in reports:
            pytest_runtest_logreport(report)
        for collector in collected:
            pytest_collectreport(collector)
    assert not record.exists()
    monkeypatch.setenv(OUTCOMES_FILE_ENV, str(record))
    for report in reports:
        pytest_runtest_logreport(report)
    for collector in collected:
        pytest_collectreport(collector)
    assert record.read_text(encoding="utf-8") == (
        f"passed\t{_PASSES}\t\n"
        + f"failed\t{_FAILS}\t\n"
        + f"skipped\t{_SKIPS}\tSkipped: no library\n"
        + f"skipped\t{_SKIPS}\t\n"
        + f"skipped\t{_WHOLE}\tSkipped: whole\n"
    )


def test_the_record_reads_back_as_the_runs_outcomes(tmp_path: Path) -> None:
    """Each line counts its test as seen, a failure once, a skip with its reason whole, in order."""
    record = tmp_path / "tree.outcomes"
    assert read_outcomes(record, RunExit(5)) == Outcomes(RunExit(5), (), (), {})
    _ = record.write_text(
        f"passed\t{_PASSES}\t\n"
        + f"failed\t{_FAILS}\t\n"
        + f"skipped\t{_WHOLE}\t\n"
        + f"failed\t{_PASSES}\t\n"
        + f"failed\t{_FAILS}\t\n"
        + f"skipped\t{_SKIPS}\tSkipped: a\tb\n",
        encoding="utf-8",
    )
    outcomes = read_outcomes(record, RunExit(1))
    assert outcomes == Outcomes(
        RunExit(1),
        (_PASSES, _FAILS, _WHOLE, _SKIPS),
        (_FAILS, _PASSES),
        {_WHOLE: SkipReason(""), _SKIPS: SkipReason("Skipped: a\tb")},
    )
    assert list(outcomes.skipped) == [_WHOLE, _SKIPS]


_CLEAN = Outcomes(RunExit(0), (_PASSES, _SKIPS), (), {_SKIPS: _NO_LIBRARY})


@pytest.mark.parametrize(
    ("tree", "copy", "found"),
    [
        (_CLEAN, _CLEAN, []),
        (
            Outcomes(RunExit(1), (_PASSES, _FAILS), (_FAILS,), {}),
            Outcomes(RunExit(0), (_PASSES, _FAILS), (), {}),
            ["the run in the tree exited 1", f"fails in the tree: {_FAILS}"],
        ),
        (
            Outcomes(RunExit(1), (_PASSES, _FAILS), (_FAILS,), {}),
            Outcomes(RunExit(1), (_PASSES, _FAILS), (_PASSES,), {}),
            [
                "the run in the tree exited 1",
                f"fails in the tree: {_FAILS}",
                "the run in the copy exited 1",
                f"fails in the copy: {_PASSES}",
            ],
        ),
        (
            Outcomes(RunExit(0), (_PASSES, _WHOLE), (), {}),
            Outcomes(
                RunExit(1),
                (_PASSES, _FAILS, _SKIPS, _WHOLE),
                (_PASSES, _FAILS),
                {_WHOLE: SkipReason("Skipped: whole"), _SKIPS: _NO_LIBRARY},
            ),
            [
                "the run in the copy exited 1",
                f"fails in the copy: {_PASSES}",
                f"fails in the copy: {_FAILS}",
                f"skips in the copy alone: {_WHOLE}: Skipped: whole",
                f"skips in the copy alone: {_SKIPS}: Skipped: no library",
            ],
        ),
        (
            _CLEAN,
            Outcomes(RunExit(5), (), (), {}),
            [
                "the run in the copy saw no test",
                "the run in the copy exited 5",
                f"never runs in the copy: {_PASSES}",
                f"never runs in the copy: {_SKIPS}",
            ],
        ),
        (
            Outcomes(RunExit(4), (), (), {}),
            Outcomes(RunExit(0), (_PASSES,), (), {}),
            ["the run in the tree saw no test", "the run in the tree exited 4"],
        ),
        (_CLEAN, Outcomes(RunExit(0), (_PASSES, _SKIPS), (), {}), []),
        (
            Outcomes(RunExit(0), (_WHOLE, _SKIPS, _PASSES, _FAILS), (), {}),
            Outcomes(RunExit(0), (_SKIPS, _PASSES, _FAILS), (), {_SKIPS: _NO_LIBRARY}),
            [
                f"skips in the copy alone: {_SKIPS}: Skipped: no library",
                f"never runs in the copy: {_WHOLE}",
            ],
        ),
        (
            Outcomes(RunExit(0), (_PASSES, _SKIPS, _FAILS), (), {}),
            Outcomes(RunExit(0), (_SKIPS,), (), {}),
            [f"never runs in the copy: {_PASSES}", f"never runs in the copy: {_FAILS}"],
        ),
    ],
    ids=[
        "alike",
        "a failure in the tree",
        "a failure in each",
        "the copy's own",
        "no test in the copy",
        "nor in the tree",
        "a skip in the tree alone",
        "a module the copy never runs",
        "two tests the copy never runs",
    ],
)
def test_the_findings_name_each_failure_skip_and_test_missing_in_the_copy(
    tree: Outcomes, copy: Outcomes, found: list[Finding]
) -> None:
    """The tree's lines, the copy's, its own skips, then what it never ran, each in run order."""
    assert preflight_findings(tree, copy) == found


def _settings(python_dir: Path, lane_words: Sequence[CommandWord]) -> None:
    """Write a ``pyproject.toml`` whose ``[tool.mutmut]`` holds ``lane_words`` in ``python_dir``."""
    quoted = ", ".join(f'"{word}"' for word in lane_words)
    python_dir.mkdir(parents=True, exist_ok=True)
    _ = (python_dir / "pyproject.toml").write_text(
        "[tool.mutmut]\n"
        + f"pytest_add_cli_args = [{quoted}]\n"
        + 'pytest_add_cli_args_test_selection = ["tests/"]\n',
        encoding="utf-8",
    )


def test_the_words_are_mutmuts_and_the_lanes_with_no_stop_at_a_failure(tmp_path: Path) -> None:
    """The words of mutmut's stats run, its selection, then the lane's, less ``-x``."""
    lane = ["--no-header", "-x", "--ignore=tests/test_a.py", "--exitfirst"]
    _settings(tmp_path, [CommandWord(word) for word in lane])
    assert lane_selection(tmp_path) == [
        "--rootdir=.",
        "--tb=native",
        "-q",
        "-p",
        "no:randomly",
        "-p",
        "no:random-order",
        "tests/",
        "--no-header",
        "--ignore=tests/test_a.py",
    ]


# A folder's tests: one passing, which writes where it ran, one failing, one
# skipping.
_FOLDER_TESTS = """\
import os
from pathlib import Path

import pytest


def test_passes(tmp_path):
    root = os.environ["PYTEST_DEBUG_TEMPROOT"]
    seen = f"{Path.cwd()}\\n{root}\\n"
    Path(__file__).with_name("seen").write_text(seen, encoding="utf-8")
    assert tmp_path.is_relative_to(root)


def test_fails():
    assert 1 == 2


def test_skips():
    pytest.skip("no library")
"""


@pytest.mark.process("the preflight's run in the tree is a pytest session of its own")
def test_a_run_starts_pytest_from_its_folder_and_goes_on_past_a_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The run's tests write their outcomes, an earlier record gone, under a root then removed.

    Its words tell pytest to stop at the first failure, as mutmut's tell its
    stats run, and a module fails to import, and the test after the failing one
    is recorded all the same.
    """
    folder = tmp_path / "folder"
    folder.mkdir()
    _ = (folder / "test_three.py").write_text(_FOLDER_TESTS, encoding="utf-8")
    _ = (folder / "test_whole.py").write_text(
        'import pytest\n\npytest.skip("whole module", allow_module_level=True)\n',
        encoding="utf-8",
    )
    _ = (folder / "test_broken.py").write_text("import no_such_module\n", encoding="utf-8")
    record = tmp_path / "tree.outcomes"
    _ = record.write_text(f"failed\t{_FAILS}\t\n", encoding="utf-8")
    monkeypatch.setenv("PYTHONPATH", str(REPO_ROOT))
    words = ["-p", "tools.mutation_witness", "-x", "-q", "-p", "no:cacheprovider", "."]
    outcomes = run_selection(folder, [CommandWord(word) for word in words], record)
    assert outcomes == Outcomes(
        RunExit(1),
        (
            TestId("test_broken.py"),
            TestId("test_whole.py"),
            TestId("test_three.py::test_passes"),
            TestId("test_three.py::test_fails"),
            TestId("test_three.py::test_skips"),
        ),
        (TestId("test_broken.py"), TestId("test_three.py::test_fails")),
        {
            TestId("test_three.py::test_skips"): SkipReason("Skipped: no library"),
            TestId("test_whole.py"): SkipReason("Skipped: whole module"),
        },
    )
    cwd, root = (folder / "seen").read_text(encoding="utf-8").splitlines()
    assert cwd == str(folder)
    assert Path(root).name.startswith("pytest-root-")
    assert not Path(root).exists()


# How many failures end a pytest run, 0 for a run that no failure ends.
_Failures = NewType("_Failures", int)


@pytest.mark.parametrize(
    ("named", "stop"),
    [(None, 1), ("", 1), (os.devnull, 0)],
    ids=["no file", "an empty name", "a file"],
)
def test_the_stop_at_a_failure_is_lifted_only_while_a_file_is_named(
    pytester: pytest.Pytester,
    monkeypatch: pytest.MonkeyPatch,
    named: EnvValue | None,
    stop: _Failures,
) -> None:
    """A run told ``-x`` keeps its stops, unless its outcomes are recorded."""
    if named is None:
        monkeypatch.delenv(OUTCOMES_FILE_ENV, raising=False)
    else:
        monkeypatch.setenv(OUTCOMES_FILE_ENV, named)
    config = pytester.parseconfig("-x")
    pytest_configure(config)
    stops = (config.getoption("maxfail"), config.getoption("continue_on_collection_errors"))
    assert stops == (stop, stop == 0)


class _TreeRun(NamedTuple):
    """The run of the selection the wrapper asked for: where, with what, recorded where."""

    folder: Path
    words: list[CommandWord]
    record: Path


class _StoppedError(Exception):
    """What a stats run raises when pytest refuses its words."""


class _Lane(NamedTuple):
    """A lane's folders, and the runs in the tree asked for, each of which passes one test."""

    python_dir: Path
    witness_dir: Path
    runs: list[_TreeRun]


@pytest.fixture(name="lane")
def _lane(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> _Lane:
    """Make the lane's folders and stand for its run in the tree."""
    lane = _Lane(tmp_path / "python", tmp_path / "python-witness", [])

    def in_the_tree(folder: Path, words: Sequence[CommandWord], record: Path) -> Outcomes:
        lane.runs.append(_TreeRun(folder, list(words), record))
        return Outcomes(RunExit(0), (_PASSES,), (), {})

    _settings(lane.python_dir, [CommandWord("--no-header")])
    lane.witness_dir.mkdir()
    monkeypatch.setattr(mutation_witness, "run_selection", in_the_tree)
    return lane


class _StatsRun(NamedTuple):
    """A stats run: what its tests record, its exit, the wrapper's answer and its findings."""

    wrote: Prose
    exits: RunExit
    answer: RunExit
    found: list[Finding]


# The variable names no file before the stats run, or one that is not the copy's.
@pytest.mark.parametrize("held", [None, EnvValue(os.devnull)], ids=["unnamed", "named"])
@pytest.mark.parametrize(
    "stats_run",
    [
        _StatsRun(Prose(f"passed\t{_PASSES}\t\n"), RunExit(0), RunExit(0), []),
        _StatsRun(
            Prose(f"failed\t{_PASSES}\t\n"),
            RunExit(1),
            RunExit(7),
            [
                Finding("the run in the copy exited 1"),
                Finding(f"fails in the copy: {_PASSES}"),
            ],
        ),
        _StatsRun(
            Prose(f"skipped\t{_PASSES}\tSkipped: no library\n"),
            RunExit(0),
            RunExit(7),
            [Finding(f"skips in the copy alone: {_PASSES}: Skipped: no library")],
        ),
    ],
    ids=["alike", "a failure", "a skip"],
)
def test_the_stats_run_is_held_to_the_tree_and_a_finding_stops_mutmut(
    monkeypatch: pytest.MonkeyPatch, lane: _Lane, held: EnvValue | None, stats_run: _StatsRun
) -> None:
    """The tree runs first, then the stats run, whose tests alone write the copy's record.

    An earlier sweep's record is gone, the variable is given back, and a finding
    answers ``refused`` whatever the stats run answered.
    """
    record = lane.witness_dir / "copy.outcomes"
    _ = record.write_text(f"failed\t{_FAILS}\t\n", encoding="utf-8")
    if held is None:
        monkeypatch.delenv(OUTCOMES_FILE_ENV, raising=False)
    else:
        monkeypatch.setenv(OUTCOMES_FILE_ENV, held)
    got: list[Sequence[TestId]] = []

    def stats(*, tests: Sequence[TestId]) -> RunExit:
        words = lane_selection(lane.python_dir)
        tree = lane.witness_dir / "tree.outcomes"
        assert lane.runs == [_TreeRun(lane.python_dir, words, tree)]
        got.append(tests)
        with Path(os.environ[OUTCOMES_FILE_ENV]).open("a", encoding="utf-8") as outcomes:
            _ = outcomes.write(stats_run.wrote)
        return stats_run.exits

    run = preflighted(stats, lane.python_dir, lane.witness_dir, RunExit(7))
    assert run(tests=[_PASSES]) == stats_run.answer
    assert got == [[_PASSES]]
    assert record.read_text(encoding="utf-8") == stats_run.wrote
    assert os.environ.get(OUTCOMES_FILE_ENV) == held
    findings = (lane.witness_dir / PREFLIGHT_FILE).read_text(encoding="utf-8")
    assert findings == "".join(f"{line}\n" for line in stats_run.found)


def test_a_stats_run_that_raises_raises_on_and_leaves_no_findings(
    monkeypatch: pytest.MonkeyPatch, lane: _Lane
) -> None:
    """The variable is given back, and the missing record fails the lane."""
    monkeypatch.delenv(OUTCOMES_FILE_ENV, raising=False)

    def stats() -> RunExit:
        raise _StoppedError

    run = preflighted(stats, lane.python_dir, lane.witness_dir, RunExit(7))
    with pytest.raises(_StoppedError):
        _ = run()
    assert len(lane.runs) == 1
    assert os.environ.get(OUTCOMES_FILE_ENV) is None
    assert not (lane.witness_dir / PREFLIGHT_FILE).exists()


def test_the_suite_loads_the_preflights_report_hooks(request: pytest.FixtureRequest) -> None:
    """The conftest registers the witness module, so its report hooks run in every session."""
    assert request.config.pluginmanager.get_plugin("tools.mutation_witness") is mutation_witness
    assert os.environ.get(OUTCOMES_FILE_ENV) is None
