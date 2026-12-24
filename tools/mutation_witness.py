# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""mutmut, run with a witness of each mutant's run that does not return.

mutmut's fork server runs each mutant's tests in a child of its own, whose
standard output and error are ``/dev/null``.  A child whose run raises exits
-1, which is 255, and mutmut files it as a timeout and keeps nothing of it; a
child that ends its process leaves only its exit status.  This program wraps
``PytestRunner.run_tests`` in mutmut's own process and then hands mutmut's
command line the arguments it does not take itself, so every child the fork
server forks runs the wrapper.

While a mutant's tests run, ``<witness dir>/<mutant>.running`` holds the
mutant's name, pytest's output, and a ``started <test>`` line as each test
begins, every write reaching the file as it is made.  A run that returns
removes it.  A run that raises appends the traceback, renames it
``<mutant>.txt`` and raises on unchanged, so mutmut sees what it saw before.  A
run that ends its process, by the kernel's runtime exiting, a signal or
mutmut's own timeout, leaves the ``.running`` file naming the test it was in.
The runs naming no mutant, the clean run and the forced-fail run, are left
alone: the forced-fail run's conftest import fails by design.

The test suite loads this module as a pytest plugin for its start lines
(``python/tests/conftest.py``), which write only while the witness names its
file in ``ALETHEIA_MUTATION_WITNESS``, set in the mutant's process alone.

Run as ``cd python && PYTHONPATH=.. .venv/bin/python -m tools.mutation_witness
--witness-dir DIR run``, as ``tools/mutation_run.py`` does before it reads
``DIR``.  The wrapper reads the mutant's name through ``run_tests``'s own
signature, by position or keyword, and refuses to start mutmut on one that has
no ``mutant_name``.  Each named run is tallied in ``witnessed-runs.log`` before
its tests start, and the lane fails when a mutant mutmut ran a child for is
missing from it, so a mutmut that stopped calling ``run_tests`` cannot switch
the witness off unseen.

A mutant that hands the library an address through a C int keeps its low 32
bits, which still name the block wherever the block lies below 2^32, as an
interpreter built without position independence places its heap; one built
with it places the heap above.  Where the lane's own heap starts below 2^32,
it runs mutmut under ``PLACEMENT_ENV``, where glibc's malloc places every
block by mmap, above 4 GiB, and on every host a run whose process's heap
starts below 2^32 when its tests end leaves ``<mutant>.heap`` naming where,
which fails the lane.
With ``--shard K/N`` the wrapper deals mutmut's mutants as cargo-mutants
deals its own: ``collect_source_file_mutation_data``, which lists every
mutant for mutmut's run, is wrapped to keep every N-th of the sorted names
from the K-th, so N runs of one tree test every mutant once between them
(``tools/mutation_python.py`` holds them to that).
mutmut's first test run, its stats run, is held to the tree.  The wrapper of
``PytestRunner.run_stats`` first runs the lane's selection from ``python/``,
then the stats run, which runs it from mutmut's fresh copy under
``python/mutants/``.  Both name a file in ``ALETHEIA_MUTATION_OUTCOMES``, to
which this plugin's report hooks write each test's outcome, kept as
``<witness dir>/tree.outcomes`` and ``copy.outcomes``.  While the variable
names a file, the plugin also lifts the stop at the first failure that mutmut
gives its stats run, and pytest's own at a module it cannot import, so the
record names every failure.  The wrapper writes
``<witness dir>/preflight.findings``, one line per test that fails in either
run, skips in the copy alone or never runs there, and a finding stops mutmut
there, as a stats run that failed would: such a test kills no mutant, whatever
the board says.
This module imports nothing of the package under test: mutmut's children must
import the mutated copy, never one this process already holds.
"""

from __future__ import annotations

import argparse
import inspect
import io
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib
import traceback
from enum import StrEnum
from importlib import import_module
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType, NoReturn, Protocol, TypedDict, cast

# The shared tools module imports only the standard library: the witness runs
# before mutmut puts its copy of the library first on the import path, and a
# library module imported here would run as written in every mutant's tests.
from tools._common import PYTEST_ROOT_ENV, CommandWord, EnvName, EnvValue

if TYPE_CHECKING:
    from collections.abc import Callable, Sequence

    import click
    import pytest
    from mutmut.mutation.data import SourceFileMutationData
    from mutmut.runners.harness import PytestRunner

    # mutmut's listing as its run calls it, which a shard's deal wraps.
    type _MutmutLister = Lister[
        SourceFileMutationData, MutmutExit | None, dict[SourcePath, SourceFileMutationData]
    ]

    class _MutmutTable(TypedDict):
        """The part of ``[tool.mutmut]`` the preflight runs: pytest's words and its selection."""

        pytest_add_cli_args: list[CommandWord]
        pytest_add_cli_args_test_selection: list[CommandWord]

    class _ToolTables(TypedDict):
        """The part of ``[tool]`` the preflight reads."""

        mutmut: _MutmutTable

    class _Settings(TypedDict):
        """The part of ``pyproject.toml`` the preflight reads."""

        tool: _ToolTables

    class _MutmutMain(Protocol):
        """The part of ``mutmut.__main__`` the witness runs and deals."""

        @property
        def cli(self) -> click.Group:
            """The command line mutmut runs."""
            ...

        @property
        def collect_source_file_mutation_data(self) -> _MutmutLister:
            """The listing mutmut's run calls, looked up in the module as it runs."""
            ...

        @collect_source_file_mutation_data.setter
        def collect_source_file_mutation_data(self, listing: _MutmutLister) -> None:
            """Replace the listing, as the deal does."""


# The variable naming the file a mutant's run writes to, set in its process alone.
WITNESS_FILE_ENV: EnvName = EnvName("ALETHEIA_MUTATION_WITNESS")

# The variable naming the file a preflight run's tests write their outcomes to.
OUTCOMES_FILE_ENV: EnvName = EnvName("ALETHEIA_MUTATION_OUTCOMES")

# The file in the witness directory holding the preflight's findings, one per line.
PREFLIGHT_FILE = "preflight.findings"

# The words mutmut's stats run gives pytest before its selection (``PytestRunner``).
_MUTMUT_WORDS = tuple(
    map(
        CommandWord,
        ("--rootdir=.", "--tb=native", "-q", "-p", "no:randomly", "-p", "no:random-order"),
    )
)

# The words that stop a pytest run at its first failure, which the run in the tree is not given.
_STOP_AT_FIRST = frozenset({"-x", "--exitfirst"})


class RunParameter(StrEnum):
    """The parameter of mutmut's ``run_tests`` the witness reads: the mutant whose tests run."""

    MUTANT = "mutant_name"


# The file in the witness directory holding one line per named run, its mutant's name.
TALLY_FILE = "witnessed-runs.log"

# A mutant's name as mutmut gives it, which names its witness files.
MutantName = NewType("MutantName", str)

# A pytest node id, as pytest names a test it starts.
TestId = NewType("TestId", str)

# A pytest run's exit status.
RunExit = NewType("RunExit", int)

# What a pytest report says of why a test skipped.
SkipReason = NewType("SkipReason", str)

# One line of the preflight's record: a test that fails, or skips in the copy alone.
Finding = NewType("Finding", str)

# An address in a process's memory.
Address = NewType("Address", int)

# A process's memory map, as /proc/<pid>/maps writes it.
MapsText = NewType("MapsText", str)

# The map a mutant's run reads when its tests end: its own process's.
PROCESS_MAPS = Path("/proc/self/maps")

# Every block by mmap, also past the 65,536 live mmapped blocks after which
# malloc would grow the heap again, which a process running the whole suite passes.
PLACEMENT_ENV: dict[EnvName, EnvValue] = {
    EnvName("MALLOC_MMAP_THRESHOLD_"): EnvValue("0"),
    EnvName("MALLOC_MMAP_MAX_"): EnvValue("2147483647"),
}

# The suffix of the file a mutant's run leaves when its process's heap starts below 2^32.
LOW_HEAP_SUFFIX = ".heap"

# The first address a C int cannot hold.
_PAST_32_BITS = Address(1 << 32)


def low_heap(maps: MapsText) -> Address | None:
    """Return where the heap ``maps`` names starts, where that is below 2^32, else None."""
    for line in maps.splitlines():
        if line.endswith("[heap]"):
            start = Address(int(line.partition("-")[0], 16))
            return start if start < _PAST_32_BITS else None
    return None


def placement_env(maps: Path) -> dict[EnvName, EnvValue]:
    """Return ``PLACEMENT_ENV`` where ``maps`` puts the heap below 2^32, else nothing.

    Above it the settings change no verdict and slow every allocation.
    """
    heap = low_heap(MapsText(maps.read_text(encoding="utf-8", errors="replace")))
    return {} if heap is None else PLACEMENT_ENV


def _leave_low_heap(witness_dir: Path, mutant: MutantName, maps: Path) -> None:
    """Leave ``<mutant>.heap`` naming where the heap starts, where ``maps`` puts it below 2^32."""
    heap = low_heap(MapsText(maps.read_text(encoding="utf-8", errors="replace")))
    if heap is not None:
        _ = (witness_dir / f"{mutant}{LOW_HEAP_SUFFIX}").write_text(
            f"{heap:#x}\n", encoding="utf-8"
        )


def witness_path(witness_dir: Path, mutant: MutantName) -> Path:
    """Return the file the witness of ``mutant``'s raising run is renamed to."""
    return witness_dir / f"{mutant}.txt"


def running_path(witness_dir: Path, mutant: MutantName) -> Path:
    """Return the file ``mutant``'s run writes to while it runs, left where it never returns."""
    return witness_dir / f"{mutant}.running"


def pytest_runtest_logstart(nodeid: TestId) -> None:
    """Append ``started <nodeid>`` to the file the witness names, while it names one."""
    running = os.environ.get(WITNESS_FILE_ENV)
    if running:
        with Path(running).open("a", encoding="utf-8") as record:
            _ = record.write(f"started {nodeid}\n")


def pytest_configure(config: pytest.Config) -> None:
    """Let a preflight run go on past a failure, so that its record names every one.

    mutmut gives its stats run ``-x``, which no setting of its own takes back,
    and pytest runs no test where a module cannot be imported.
    """
    if os.environ.get(OUTCOMES_FILE_ENV):
        config.option.maxfail = 0
        config.option.continue_on_collection_errors = True


def _record_outcome(report: pytest.TestReport | pytest.CollectReport) -> None:
    """Append a report's outcome to the file a preflight run names, while it names one.

    A line is the outcome, the node id and, for a skip, its reason, split by tabs:
    one per test that runs to its call, and one per phase or collector that fails
    or skips, as a module does that skips whole.  A pytest session that a test
    starts in a process of its own inherits the variable and writes its tests'
    lines to the same file, so a skip there is named too.
    """
    outcomes = os.environ.get(OUTCOMES_FILE_ENV)
    if not outcomes or (report.passed and report.when != "call"):
        return
    # pytest gives a skip, and only a skip, as its path, line and reason.
    reason = report.longrepr[2] if isinstance(report.longrepr, tuple) else ""
    line = "\t".join((report.outcome, report.nodeid, " ".join(reason.splitlines())))
    with Path(outcomes).open("a", encoding="utf-8") as record:
        _ = record.write(f"{line}\n")


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    """Record a test's outcome for a preflight run (:func:`_record_outcome`)."""
    _record_outcome(report)


def pytest_collectreport(report: pytest.CollectReport) -> None:
    """Record a collector's failure or skip for a preflight run (:func:`_record_outcome`)."""
    _record_outcome(report)


class Outcomes(NamedTuple):
    """What a run of the lane's selection gave: its exit, the tests it saw, failed and skipped.

    Each keeps the order the run recorded its tests in.
    """

    status: RunExit
    seen: tuple[TestId, ...]
    failed: tuple[TestId, ...]
    skipped: dict[TestId, SkipReason]


def read_outcomes(record: Path, status: RunExit) -> Outcomes:
    """Return what :func:`_record_outcome` wrote to ``record``, if it made one."""
    lines = record.read_text(encoding="utf-8").splitlines() if record.is_file() else []
    seen: list[TestId] = []
    failed: list[TestId] = []
    skipped: dict[TestId, SkipReason] = {}
    for line in lines:
        outcome, nodeid, reason = line.split("\t", 2)
        test = TestId(nodeid)
        seen.append(test)
        if outcome == "failed" and test not in failed:
            failed.append(test)
        elif outcome == "skipped":
            skipped[test] = SkipReason(reason)
    return Outcomes(status, tuple(dict.fromkeys(seen)), tuple(failed), skipped)


def preflight_findings(tree: Outcomes, copy: Outcomes) -> list[Finding]:
    """Return a line per test that fails in either run, skips in the copy alone or never runs there.

    A run that saw no test, or exited other than 0, is a line of its own: its
    tests' outcomes say nothing of the ones it never reached.  The tree's lines
    come first, and each run's tests in the order it ran them.
    """
    found: list[Finding] = []
    for where, run in (("tree", tree), ("copy", copy)):
        if not run.seen:
            found.append(Finding(f"the run in the {where} saw no test"))
        if run.status != 0:
            found.append(Finding(f"the run in the {where} exited {run.status}"))
        found += [Finding(f"fails in the {where}: {test}") for test in run.failed]
    found += [
        Finding(f"skips in the copy alone: {test}: {reason}")
        for test, reason in copy.skipped.items()
        if test not in tree.skipped
    ]
    in_copy = set(copy.seen)
    found += [
        Finding(f"never runs in the copy: {test}") for test in tree.seen if test not in in_copy
    ]
    return found


def lane_selection(python_dir: Path) -> list[CommandWord]:
    """Return mutmut's pytest words for the lane from ``python_dir``'s settings, with no ``-x``.

    They are the words of mutmut's own stats run, in its order, less its stop at
    the first failure and any the settings add.
    """
    with (python_dir / "pyproject.toml").open("rb") as settings:
        table = cast("_Settings", tomllib.load(settings))["tool"]["mutmut"]
    words = [
        *_MUTMUT_WORDS,
        *table["pytest_add_cli_args_test_selection"],
        *table["pytest_add_cli_args"],
    ]
    return [word for word in words if word not in _STOP_AT_FIRST]


def run_selection(folder: Path, words: Sequence[CommandWord], record: Path) -> Outcomes:
    """Run pytest on ``words`` from ``folder``; return what it gave.

    Its tests write their outcomes to ``record`` as they end, an earlier
    record removed first.  Its pytest makes its temporary folders in a fresh folder
    (``PYTEST_ROOT_ENV``), removed when it ends.
    """
    record.unlink(missing_ok=True)
    root = tempfile.mkdtemp(prefix="pytest-root-")
    env = {**os.environ, PYTEST_ROOT_ENV: root, OUTCOMES_FILE_ENV: str(record)}
    try:
        done = subprocess.run(
            [sys.executable, "-m", "pytest", *words], cwd=folder, env=env, check=False
        )
    finally:
        shutil.rmtree(root)
    return read_outcomes(record, RunExit(done.returncode))


def preflighted[**P, R: int](
    run_stats: Callable[P, R], python_dir: Path, witness_dir: Path, refused: R
) -> Callable[P, R]:
    """Return ``run_stats`` wrapped to hold its tests' outcomes to the tree's.

    ``run_stats`` is mutmut's ``PytestRunner.run_stats``, the first test run of a
    sweep, made in mutmut's fresh copy.  The wrapper runs the lane's selection
    in ``python_dir`` before it.  Each run's outcomes stay in ``witness_dir``, as
    ``tree.outcomes`` and ``copy.outcomes``, and what the two show goes to
    ``PREFLIGHT_FILE``.  A finding stops mutmut there: the wrapper answers
    ``refused``, as a stats run that failed would.
    """

    def run(*args: P.args, **kwargs: P.kwargs) -> R:
        words = lane_selection(python_dir)
        tree = run_selection(python_dir, words, witness_dir / "tree.outcomes")
        record = witness_dir / "copy.outcomes"
        record.unlink(missing_ok=True)
        named = _held(OUTCOMES_FILE_ENV)
        os.environ[OUTCOMES_FILE_ENV] = str(record)
        try:
            answer = run_stats(*args, **kwargs)
        finally:
            _give_back(OUTCOMES_FILE_ENV, named)
        found = preflight_findings(tree, read_outcomes(record, RunExit(answer)))
        _ = (witness_dir / PREFLIGHT_FILE).write_text(
            "".join(f"{line}\n" for line in found), encoding="utf-8"
        )
        return refused if found else answer

    return run


def witnessed[**P, R](run_tests: Callable[P, R], witness_dir: Path, maps: Path) -> Callable[P, R]:
    """Return ``run_tests`` wrapped so a mutant's run that does not return leaves its witness.

    ``run_tests`` is mutmut's ``PytestRunner.run_tests``, whose ``mutant_name``
    names the mutant, ``None`` for the runs naming none.  A ``run_tests``
    without that parameter is refused here, before any run.  A run that
    returns or raises reads its process's heap from ``maps`` as it ends.

    A named run's pytest makes its temporary folders in a fresh folder
    (``PYTEST_ROOT_ENV``), removed when the run returns or raises.
    """
    signature = inspect.signature(run_tests)
    if RunParameter.MUTANT not in signature.parameters:
        message = f"{run_tests!r} takes no {RunParameter.MUTANT}: no mutant's run could be told"
        raise TypeError(message)

    def run(*args: P.args, **kwargs: P.kwargs) -> R:
        match signature.bind(*args, **kwargs).arguments:
            case {RunParameter.MUTANT: str() as mutant}:
                name = MutantName(mutant)
            case _:
                return run_tests(*args, **kwargs)
        with (witness_dir / TALLY_FILE).open("a", encoding="utf-8") as tally:
            _ = tally.write(f"{name}\n")
        running = running_path(witness_dir, name)
        saved = sys.stdout, sys.stderr
        named = _held(WITNESS_FILE_ENV)
        held_root = _held(PYTEST_ROOT_ENV)
        root = tempfile.mkdtemp(prefix="pytest-root-")
        # Unbuffered and appended to, so the start lines interleave in order and
        # a process that ends keeps every byte written before it did.
        raw = io.FileIO(running, "a")
        with io.TextIOWrapper(raw, encoding="utf-8", write_through=True) as output:
            _ = output.write(f"{name}\n")
            os.environ[WITNESS_FILE_ENV] = str(running)
            os.environ[PYTEST_ROOT_ENV] = root
            sys.stdout = sys.stderr = output
            try:
                result = run_tests(*args, **kwargs)
            except BaseException:
                _ = output.write(f"\n{traceback.format_exc()}")
                _ = running.replace(witness_path(witness_dir, name))
                raise
            finally:
                sys.stdout, sys.stderr = saved
                _give_back(WITNESS_FILE_ENV, named)
                _give_back(PYTEST_ROOT_ENV, held_root)
                shutil.rmtree(root)
                _leave_low_heap(witness_dir, name, maps)
        running.unlink()
        return result

    return run


def _held(name: EnvName) -> EnvValue | None:
    """Return the value of the variable ``name``, where it is set."""
    held = os.environ.get(name)
    return None if held is None else EnvValue(held)


def _give_back(name: EnvName, held: EnvValue | None) -> None:
    """Set the variable ``name`` back to ``held``, or remove it where it was not set."""
    if held is None:
        _ = os.environ.pop(name, None)
    else:
        os.environ[name] = held


# A shard's place among the shards a deal makes, from one, and how many it makes.
ShardPlace = NewType("ShardPlace", int)
ShardCount = NewType("ShardCount", int)

# The text ``--shard`` takes, ``K/N``.
DealText = NewType("DealText", str)


class Deal(NamedTuple):
    """The shard a run tests: the ``place``-th of ``shards``."""

    place: ShardPlace
    shards: ShardCount


def parse_deal(text: DealText) -> Deal:
    """Read ``K/N``, a shard from one to N of N; raise ``argparse.ArgumentTypeError`` else."""
    place, _, shards = text.partition("/")
    if not (place.isdigit() and shards.isdigit() and 1 <= int(place) <= int(shards)):
        message = f"{text!r} is not K/N with 1 <= K <= N"
        raise argparse.ArgumentTypeError(message)
    return Deal(ShardPlace(int(place)), ShardCount(int(shards)))


# A mutant as mutmut's listing gives it: its file's data, its name, its exit so far.
type ListedMutant[Data, Exit] = tuple[Data, MutantName, Exit]

# The mutants mutmut's listing gives it to run.
type ListedMutants[Data, Exit] = list[ListedMutant[Data, Exit]]

# What mutmut's listing returns: the mutants to run, and every file's data by path.
type Listing[Data, Exit, Files] = tuple[ListedMutants[Data, Exit], Files]

# mutmut's listing, called with ``mutant_names`` alone.
type Lister[Data, Exit, Files] = Callable[..., Listing[Data, Exit, Files]]

# A mutant's exit as mutmut files it, and a source file as mutmut keys its data.
MutmutExit = NewType("MutmutExit", int)
SourcePath = NewType("SourcePath", str)


def dealt[D, R](mutants: Sequence[ListedMutant[D, R]], deal: Deal) -> ListedMutants[D, R]:
    """Keep the mutants ``deal`` gives its shard: every N-th of their sorted names from the K-th."""
    names = sorted(name for _, name, _ in mutants)
    mine = set(names[deal.place - 1 :: deal.shards])
    return [mutant for mutant in mutants if mutant[1] in mine]


def dealing[D, R, B](collect: Lister[D, R, B], deal: Deal) -> Lister[D, R, B]:
    """Return mutmut's mutant listing wrapped to keep the mutants ``deal`` gives its shard."""

    def collect_dealt(*, mutant_names: Sequence[MutantName]) -> Listing[D, R, B]:
        mutants, by_path = collect(mutant_names=mutant_names)
        return dealt(mutants, deal), by_path

    return collect_dealt


class _Options(argparse.Namespace):
    """The options of the witness's own, mutmut's left aside."""

    witness_dir: Path
    shard: Deal | None


def main(argv: list[CommandWord] | None = None) -> NoReturn:
    """Install the witness in this process, then run mutmut's command line on the rest."""
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    _ = parser.add_argument(
        "--witness-dir",
        type=Path,
        required=True,
        help="the directory each mutant run that does not return leaves its witness in",
    )
    _ = parser.add_argument(
        "--shard",
        type=lambda text: parse_deal(DealText(text)),
        help="test only the mutants a deal into N shards gives the K-th: K/N",
    )
    known, rest = parser.parse_known_args(argv, namespace=_Options())
    known.witness_dir.mkdir(parents=True, exist_ok=True)
    # mutmut is the mutation extra's alone, so it is imported where it is used.
    runner = cast("type[PytestRunner]", import_module("mutmut.runners.harness").PytestRunner)
    runner.run_tests = witnessed(runner.run_tests, known.witness_dir, PROCESS_MAPS)
    # A record left by an earlier sweep would pass for this one's.
    (known.witness_dir / PREFLIGHT_FILE).unlink(missing_ok=True)
    # A stats run that fails exits 1, which mutmut reports and stops at.
    runner.run_stats = preflighted(runner.run_stats, Path.cwd(), known.witness_dir, 1)
    mutmut_main = cast("_MutmutMain", import_module("mutmut.__main__"))
    if known.shard is not None:
        # mutmut's run looks the listing up in its module as it runs.
        mutmut_main.collect_source_file_mutation_data = dealing(
            mutmut_main.collect_source_file_mutation_data, known.shard
        )
    mutmut_main.cli.main(args=rest, prog_name="mutmut")
    raise SystemExit(0)


if __name__ == "__main__":
    main()
