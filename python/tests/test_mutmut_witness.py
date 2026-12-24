# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The mutmut witness gate asks each fact from a scratch project and names each it refuses.

``tools/check_mutmut_witness.py`` asks the venv's mutmut, through its own code,
for what the Python lane's witness and its checks read.  These tests stand in
for the facts: every refusal is named and fails the gate, a venv without
mutmut is no answer, an import failing for another package is raised, the
facts are asked from a scratch project that names one source, turns the log
on and names its pytest words, and out of scope the gate asks nothing.  The
stand-ins' stats run asks the test runner's ``run_stats``, stops on a runner
answering 1 and hands pytest the preflight's words and ``-x``, or moves one of
those facts.  What the pinned mutmut itself answers is the gate's own run in
the mutation lane.
"""

from __future__ import annotations

import collections
import functools
import importlib
import json
import logging
import sys
from dataclasses import dataclass, field
from pathlib import Path
from types import SimpleNamespace
from typing import TYPE_CHECKING, Literal, NamedTuple, NewType, Protocol, Self, cast

import pytest

from tools import check_mutmut_witness
from tools._common import CommandWord, emit
from tools.check_mutmut_operators import INSTALL_HINT
from tools.check_mutmut_witness import STATUSES, check
from tools.mutation_witness import lane_selection

from aletheia.common_types import ExitStatus, Prose

if TYPE_CHECKING:
    from collections.abc import Callable, Iterator
    from types import ModuleType

    from tools.mutation_witness import MutantName, TestId
    from tools.pin_scope import PinGate

# A dotted module name, as import_module takes it.
ModuleName = NewType("ModuleName", str)


def _refusing(missing: ModuleName) -> ModuleType:
    """Fail the import of ``missing`` as a venv without it would."""
    raise ImportError(name=missing)


def test_each_refused_fact_is_named_and_fails_the_gate(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """Every fact mutmut no longer holds reaches stdout, in order, and the gate exits 1."""

    def refused(_scratch: Path) -> list[Prose]:
        return [Prose("the first fact"), Prose("the second fact")]

    monkeypatch.setattr(check_mutmut_witness, "facts_refused", refused)
    assert check() == ExitStatus(1)
    assert capsys.readouterr().out == (
        "check-mutmut-witness: the first fact\ncheck-mutmut-witness: the second fact\n"
    )


def test_every_fact_holding_passes_silently(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """With no fact refused the gate exits 0 and writes nothing."""

    def holding(_scratch: Path) -> list[Prose]:
        return []

    monkeypatch.setattr(check_mutmut_witness, "facts_refused", holding)
    assert check() == ExitStatus(0)
    assert capsys.readouterr() == ("", "")


def test_the_facts_are_asked_from_a_scratch_project(monkeypatch: pytest.MonkeyPatch) -> None:
    """The facts are asked inside a project made for them, since mutmut reads the one it runs in."""
    seen: list[Prose] = []
    before = Path.cwd()

    def looking(scratch: Path) -> list[Prose]:
        seen.extend(
            [
                Prose(str(Path.cwd() == scratch)),
                Prose((scratch / "pyproject.toml").read_text(encoding="utf-8")),
                Prose((scratch / "m.py").read_text(encoding="utf-8")),
            ]
        )
        return []

    monkeypatch.setattr(check_mutmut_witness, "facts_refused", looking)
    assert check() == ExitStatus(0)
    assert seen == ["True", _SCRATCH_PROJECT, ""]
    assert Path.cwd() == before


def test_a_venv_without_mutmut_is_no_answer(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """Without mutmut the gate exits 2 and names the extra that installs it."""

    def importer(name: ModuleName) -> ModuleType:
        if name.split(".", 1)[0] == "mutmut":
            return _refusing(name)
        return importlib.import_module(name)

    monkeypatch.setattr(check_mutmut_witness, "import_module", importer)
    assert check() == ExitStatus(2)
    assert capsys.readouterr().out == f"check-mutmut-witness: {INSTALL_HINT}\n"


def test_an_import_that_fails_for_another_package_is_raised(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """An import failing for a module the extra does not install is a defect, raised as it is."""

    def importer(_name: ModuleName) -> ModuleType:
        return _refusing(ModuleName("yaml.loader"))

    monkeypatch.setattr(check_mutmut_witness, "import_module", importer)
    with pytest.raises(ImportError) as raised:
        _ = check()
    assert raised.value.name == "yaml.loader"


def _out_of_scope(_gate: PinGate, _root: Path) -> bool:
    """Answer that the branch moved nothing a gate rests on."""
    return False


def _never_checked() -> ExitStatus:
    """Fail the test if the gate reaches for mutmut."""
    raise AssertionError


def test_a_branch_moving_nothing_the_facts_rest_on_asks_nothing(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Out of scope, the gate passes without asking mutmut."""

    def the_tree() -> Path:
        return tmp_path

    monkeypatch.setattr(check_mutmut_witness, "git_toplevel", the_tree)
    monkeypatch.setattr(check_mutmut_witness, "gate_runs", _out_of_scope)
    monkeypatch.setattr(check_mutmut_witness, "check", _never_checked)
    monkeypatch.setattr("sys.argv", ["check_mutmut_witness"])
    assert check_mutmut_witness.main() == ExitStatus(0)


def test_in_scope_the_gate_s_verdict_is_the_check_s(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """A branch moving the pin or a reader of it gets the check's own exit status."""

    def the_tree() -> Path:
        return tmp_path

    def in_scope(_gate: PinGate, root: Path) -> bool:
        assert root == tmp_path
        return True

    def refusing() -> ExitStatus:
        return ExitStatus(1)

    monkeypatch.setattr(check_mutmut_witness, "git_toplevel", the_tree)
    monkeypatch.setattr(check_mutmut_witness, "gate_runs", in_scope)
    monkeypatch.setattr(check_mutmut_witness, "check", refusing)
    monkeypatch.setattr("sys.argv", ["check_mutmut_witness"])
    assert check_mutmut_witness.main() == ExitStatus(1)


def test_the_gate_refuses_an_argument_it_does_not_take(monkeypatch: pytest.MonkeyPatch) -> None:
    """An argument the gate does not take stops it before it reads anything."""
    monkeypatch.setattr("sys.argv", ["check_mutmut_witness", "--unknown"])
    with pytest.raises(SystemExit) as stopped:
        _ = check_mutmut_witness.main()
    assert stopped.value.code == 2


# mutmut's exit table as the pinned release files the exits the gate reads.
_TABLE = dict(STATUSES)


def _named(*, mutant_name: MutantName | None, tests: list[Prose]) -> ExitStatus:
    """Stand in for ``PytestRunner.run_tests``, naming its mutant as the pinned release does."""
    _ = mutant_name, tests
    return ExitStatus(0)


def _renamed(*, mutant: MutantName | None, tests: list[Prose]) -> ExitStatus:
    """Name the mutant under another parameter, as a later release might."""
    _ = mutant, tests
    return ExitStatus(0)


# The listing mutmut's run calls, which a shard's deal wraps.
_LISTING = Prose("collect_source_file_mutation_data")

# What the stand-in listing gives: each mutant's file data, name and exit, and
# every file's data by path.
type _ListedMutant = tuple[_SourceData, MutantName, ExitStatus | None]
type _Listed = list[_ListedMutant]
type _ByPath = dict[Prose, _SourceData]

# How the stand-in run and listing behave: as pinned, or with one fact of the deal moved.
type _ListingMove = Literal["as pinned", "called otherwise", "names", "checked only", "absent"]

# The scratch project the gate asks its facts from.
_SCRATCH_PROJECT = Prose(
    '[tool.mutmut]\nsource_paths = ["m.py"]\nlog_to_file = true\n'
    + 'pytest_add_cli_args = ["--no-header"]\n'
    + 'pytest_add_cli_args_test_selection = ["tests/"]\n'
)


class _Child(Protocol):
    """The test runner as the fork server's child holds it."""

    def run_stats(self, *, tests: list[TestId]) -> ExitStatus:
        """Run ``tests`` as mutmut's stats run does."""
        ...

    def run_tests(self, *, mutant_name: MutantName | None, tests: list[TestId]) -> ExitStatus:
        """Run ``tests`` against a mutant, or against none."""
        ...


class _ForkServer(Protocol):
    """mutmut's fork server: what its stats run asks of itself, and what asks it for one."""

    def run_in_child(self, run: Callable[[_Child], ExitStatus]) -> ExitStatus:
        """Give what ``run`` answers in a child."""
        ...

    def collect_stats(self, tests: list[TestId]) -> ExitStatus:
        """Give what the stats run of ``tests`` answers."""
        ...


def _asks_run_stats(runner: _ForkServer, tests: list[TestId]) -> ExitStatus:
    """Stand in for the fork server's ``collect_stats``, asking ``run_stats`` in a child."""

    def run_stats(child: _Child) -> ExitStatus:
        return child.run_stats(tests=tests)

    return runner.run_in_child(run_stats)


def _asks_run_tests(runner: _ForkServer, tests: list[TestId]) -> ExitStatus:
    """Ask the child's ``run_tests`` for the stats run instead, as a later release might."""

    def run_stats(child: _Child) -> ExitStatus:
        return child.run_tests(mutant_name=None, tests=tests)

    return runner.run_in_child(run_stats)


# The stats run's ask of the test runner, as pinned or as a later release might make it.
_CHILD_RUNS = {"run_stats": _asks_run_stats, "run_tests": _asks_run_tests}

# The exit mutmut's stats run stops with where its runner answers other than 0.
_STATS_STOP = ExitStatus(1)

# The word stopping pytest at its first failure.
_STOP_WORD = CommandWord("-x")


class _Stats(NamedTuple):
    """mutmut's stats run as the stand-ins behave: as pinned, or with one fact moved.

    ``added`` is what the release's words hold beyond the tree run's.  What
    the pinned release adds is read off the release itself by the gate's own
    run.  ``runs_pytest`` is false for a stats run that runs its tests by
    another route than pytest's ``main``.
    """

    asks: Literal["run_stats", "run_tests"] = "run_stats"
    stop: ExitStatus | None = _STATS_STOP
    added: tuple[CommandWord, ...] = (_STOP_WORD,)
    runs_pytest: bool = True


_PINNED_STATS = _Stats()


@dataclass(frozen=True)
class _Runner:
    """``PytestRunner`` stood in: its ``run_tests``, and a stats run handing pytest words."""

    run_tests: Callable[..., ExitStatus]
    stats: _Stats

    def __call__(self) -> Self:
        """Stand for ``PytestRunner()``: the runner mutmut's stats run builds."""
        return self

    def run_stats(self, *, tests: list[TestId]) -> ExitStatus:
        """Hand pytest what the release adds, the preflight's words from here, and ``tests``."""
        if not self.stats.runs_pytest:
            return ExitStatus(0)
        # pytest takes plain text, so each word is handed as one.
        words = [str(word) for word in (*self.stats.added, *lane_selection(Path.cwd()), *tests)]
        return ExitStatus(int(pytest.main(words, plugins=[])))


# Where and how the pinned release keeps its exits and its log.
_META_KEY = Prose("exit_code_by_key")
_META_SUFFIX = Prose(".meta")
_LOG = Prose("mutants/mutmut-debug.log")


@dataclass(frozen=True)
class _Release:
    """mutmut as the stand-ins behave: the pinned release, or it with one fact moved."""

    parameter: Literal["mutant_name", "mutant"] = "mutant_name"
    table: dict[ExitStatus | None, Prose] = field(default_factory=lambda: dict(_TABLE))
    key: Prose = _META_KEY
    suffix: Prose = _META_SUFFIX
    line: Prose | None = None
    log_to_file: bool = True
    log: Prose = _LOG


@dataclass
class _SourceData:
    """Stand in for ``SourceFileMutationData``, writing its ``.meta`` as ``release`` does."""

    release: _Release
    saved: list[_SourceData]
    path: Prose = field(kw_only=True)
    exit_code_by_key: dict[MutantName, ExitStatus | None] = field(init=False, default_factory=dict)

    def save(self) -> None:
        """Write the file's ``.meta``, and keep this data for the listing."""
        meta = Path("mutants") / f"{self.path}{self.release.suffix}"
        text = json.dumps({self.release.key: self.exit_code_by_key})
        _ = meta.write_text(text, encoding="utf-8")
        self.saved.append(self)


def _unprinted(line: Prose, *, force_output: bool = False) -> None:
    """Stand where mutmut prints its status line, which the gate puts its own printer over."""
    pytest.fail(f"mutmut's own printer was given {line!r}, force_output={force_output}")


@dataclass
class _StatsModule:
    """mutmut's ``stats`` module: its table of exits, and the printer its summary is given to."""

    status_by_exit_code: dict[ExitStatus | None, Prose]
    print_status: Callable[..., None] = _unprinted
    print_stats: Callable[..., None] = _unprinted


def _stats_collection(stats: _Stats) -> Callable[[_ForkServer], None]:
    """Stand in for mutmut's ``run_stats_collection``, stopping as ``stats`` does."""

    def run_stats_collection(runner: _ForkServer) -> None:
        answer = runner.collect_stats([])
        if answer != 0 and stats.stop is not None:
            # As mutmut's output catcher does: stdout handed back, the failure printed there.
            restored = sys.__stdout__
            assert restored is not None
            sys.stdout = restored
            emit(f"failed to collect stats. runner returned {answer}")
            raise SystemExit(stats.stop)

    return run_stats_collection


# The line mutmut's results command prints per mutant, and the line a release reshaping it would.
_RESULTS_LINE = Prose("    {name}: {status}")
_RESHAPED_LINE = Prose("{name} -> {status}")


def _results_command(
    release: _Release, saved: list[_SourceData], line: Prose
) -> Callable[..., None]:
    """Stand in for mutmut's command group, run on ``results`` over the last saved ``.meta``."""

    def results(args: list[Prose], *, prog_name: Prose, standalone_mode: bool) -> None:
        assert (args, prog_name, standalone_mode) == (["results"], "mutmut", False)
        for name, code in saved[-1].exit_code_by_key.items():
            if release.table[code] != "killed":
                emit(line.format(name=name, status=release.table[code]))

    return results


def _stand_ins(
    release: _Release,
    listing_move: _ListingMove = "as pinned",
    stats_run: _Stats = _PINNED_STATS,
    results_line: Prose = _RESULTS_LINE,
) -> dict[Prose, SimpleNamespace | _StatsModule]:
    """Return mutmut's modules as the release and each of its moves behave."""
    stats = _StatsModule(release.table)
    saved: list[_SourceData] = []

    def print_stats(by_path: _ByPath, *, force_output: bool = False) -> None:
        counts = collections.Counter(
            str(release.table[code])
            for data in by_path.values()
            for code in data.exit_code_by_key.values()
        )
        total = sum(counts.values())
        line = release.line or Prose(
            f"{total - counts['not checked']}/{total}  🎉 {counts['killed']} "
            + f"🫥 {counts['no tests']}  ⏰ {counts['timeout']}  🤔 {counts['suspicious']}  "
            + f"🙁 {counts['survived']}  🔇 {counts['skipped']}  "
            + f"🧙 {counts['caught by type check']}"
        )
        stats.print_status(line, force_output=force_output)

    def setup_file_logging() -> None:
        log = Path(release.log)
        log.parent.mkdir(parents=True, exist_ok=True)
        logging.getLogger("mutmut").addHandler(logging.FileHandler(log))

    def listing(*, mutant_names: tuple[MutantName, ...]) -> tuple[_Listed, _ByPath]:
        """Stand in for mutmut's listing of the saved file's mutants, as ``release`` gives them."""
        _ = mutant_names
        mutants = [
            (data, name, code) for data in saved for name, code in data.exit_code_by_key.items()
        ]
        if listing_move == "names":
            return cast("_Listed", [name for _, name, _ in mutants]), {}
        if listing_move == "checked only":
            mutants = [mutant for mutant in mutants if mutant[2] is not None]
        return mutants, {Prose("m.py"): saved[-1]}

    stats.print_stats = print_stats
    names = () if listing_move == "called otherwise" else (_LISTING,)
    main = SimpleNamespace(
        _run=SimpleNamespace(__code__=SimpleNamespace(co_names=names)),
        run_stats_collection=_stats_collection(stats_run),
        cli=SimpleNamespace(main=_results_command(release, saved, results_line)),
    )
    if listing_move != "absent":
        main.collect_source_file_mutation_data = listing
    config = SimpleNamespace(log_to_file=release.log_to_file)
    run_tests = _named if release.parameter == "mutant_name" else _renamed
    return {
        Prose("mutmut.runners.harness"): SimpleNamespace(
            PytestRunner=_Runner(run_tests, stats_run)
        ),
        Prose("mutmut.workers.isolation"): SimpleNamespace(
            ForkServerRunner=SimpleNamespace(collect_stats=_CHILD_RUNS[stats_run.asks])
        ),
        Prose("mutmut.stats"): stats,
        Prose("mutmut.mutation.data"): SimpleNamespace(
            SourceFileMutationData=functools.partial(_SourceData, release, saved)
        ),
        Prose("mutmut.configuration"): SimpleNamespace(config=lambda: config),
        Prose("mutmut.utils.logging_utils"): SimpleNamespace(setup_file_logging=setup_file_logging),
        Prose("mutmut.__main__"): main,
    }


@pytest.fixture(name="mutmut_logger")
def _mutmut_logger() -> Iterator[logging.Logger]:
    """Hand the ``mutmut`` logger over, and take back each handler a test added to it."""
    logger = logging.getLogger("mutmut")
    before = len(logger.handlers)
    yield logger
    for handler in logger.handlers[before:]:
        logger.removeHandler(handler)
        handler.close()


# The statuses the results command lists for the gate's mutants, all but the
# killed, and those of a release that files the exit of no tests as skipped.
_LISTED = (
    Prose("survived"),
    Prose("timeout"),
    Prose("no tests"),
    Prose("skipped"),
    Prose("caught by type check"),
    Prose("not checked"),
)
_RELABELLED = (*_LISTED[:2], Prose("skipped"), *_LISTED[3:])


def _listed(line: Prose, statuses: tuple[Prose, ...] = _LISTED) -> Prose:
    """Return what a results command printing ``line`` per mutant prints for the gate's mutants."""
    return Prose(
        "".join(
            line.format(name=f"m.x_f__mutmut_{n}", status=status) + "\n"
            for n, status in enumerate(statuses, start=2)
        )
    )


# How the gate ends a refusal of the counts it read off mutmut's line.
_NOT_THE_COUNTS = "not MutmutCounts(killed=1, survived=1, timeouts=1, skipped=1)"


@pytest.mark.parametrize(
    ("release", "refusals"),
    [
        (_Release(), []),
        (
            _Release(parameter="mutant"),
            [
                f"the witness cannot install on PytestRunner.run_tests: {_renamed!r} takes no"
                + " mutant_name: no mutant's run could be told"
            ],
        ),
        (
            _Release(table={**_TABLE, ExitStatus(33): Prose("skipped")}),
            [
                "mutmut files exit 33 as 'skipped', not 'no tests'",
                f"mutmut's results command prints {_listed(_RESULTS_LINE, _RELABELLED)!r}, "
                + f"not {_listed(_RESULTS_LINE)!r}",
                "the lane reads MutmutCounts(killed=1, survived=1, timeouts=1, skipped=0) off"
                + " mutmut's line '6/7  🎉 1 🫥 0  ⏰ 1  🤔 0  🙁 1  🔇 2  🧙 1', "
                + _NOT_THE_COUNTS,
            ],
        ),
        (
            _Release(key=Prose("exit_codes")),
            [
                "the lane cannot read mutmut's own .meta: DocumentShapeError("
                + "'<scratch>/mutants/m.py.meta: exit_code_by_key is not a mapping')"
            ],
        ),
        (
            _Release(suffix=Prose(".data")),
            [
                "the lane refuses mutmut's own .meta and line: mutmut's .meta files name 0 of the"
                + " 7 mutants its summary counts, so the witness's tally was held to no run of"
                + " the others"
            ],
        ),
        (
            _Release(line=Prose("7 judged, 1 killed")),
            [
                "the lane reads MutmutCounts(killed=0, survived=0, timeouts=0, skipped=0) off"
                + f" mutmut's line '7 judged, 1 killed', {_NOT_THE_COUNTS}",
                "the lane refuses mutmut's own .meta and line: mutmut printed no count to hold its"
                + " .meta files to, so no run was checked",
            ],
        ),
        (
            _Release(line=Prose("6/7  🎉 4 🫥 0  ⏰ 0  🤔 0  🙁 0  🔇 0  🧙 0")),
            [
                "the lane reads MutmutCounts(killed=4, survived=0, timeouts=0, skipped=0) off"
                + " mutmut's line '6/7  🎉 4 🫥 0  ⏰ 0  🤔 0  🙁 0  🔇 0  🧙 0', "
                + _NOT_THE_COUNTS
            ],
        ),
        (
            _Release(log_to_file=False),
            ["mutmut no longer reads log_to_file, so the lane's log is off"],
        ),
        (
            _Release(log=Prose("elsewhere/mutmut.log")),
            ["mutmut's file log is not mutants/mutmut-debug.log, where the lane keeps it"],
        ),
    ],
    ids=[
        "as pinned",
        "parameter renamed",
        "exit relabelled",
        "meta rekeyed",
        "meta moved",
        "line reshaped",
        "line miscounted",
        "log setting dropped",
        "log moved",
    ],
)
def test_each_fact_a_release_could_move_is_refused_by_name(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    mutmut_logger: logging.Logger,
    release: _Release,
    refusals: list[Prose],
) -> None:
    """Against mutmut as pinned nothing is refused; each fact moved alone is refused, named."""
    _ = mutmut_logger
    monkeypatch.setattr(check_mutmut_witness, "import_module", _stand_ins(release).__getitem__)
    monkeypatch.chdir(tmp_path)
    _ = (tmp_path / "pyproject.toml").write_text(_SCRATCH_PROJECT, encoding="utf-8")
    found = check_mutmut_witness.facts_refused(tmp_path)
    assert [line.replace(str(tmp_path), "<scratch>") for line in found] == refusals


def test_a_results_command_printing_other_lines_is_refused(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, mutmut_logger: logging.Logger
) -> None:
    """The gate holds the line the results command prints for each mutant not killed."""
    _ = mutmut_logger
    stand_ins = _stand_ins(_Release(), results_line=_RESHAPED_LINE)
    monkeypatch.setattr(check_mutmut_witness, "import_module", stand_ins.__getitem__)
    monkeypatch.chdir(tmp_path)
    _ = (tmp_path / "pyproject.toml").write_text(_SCRATCH_PROJECT, encoding="utf-8")
    assert check_mutmut_witness.facts_refused(tmp_path) == [
        f"mutmut's results command prints {_listed(_RESHAPED_LINE)!r}, "
        + f"not {_listed(_RESULTS_LINE)!r}"
    ]


@pytest.mark.parametrize(
    ("listing_move", "refusal"),
    [
        (
            "called otherwise",
            "mutmut's run does not look collect_source_file_mutation_data up in its module: no"
            + " shard is dealt",
        ),
        ("absent", "mutmut has no collect_source_file_mutation_data for a shard's deal to wrap"),
        (
            "names",
            "mutmut's listing no longer gives each mutant's data, name and exit:"
            + " ValueError('too many values to unpack (expected 3)')",
        ),
        (
            "checked only",
            "the first shard of two is dealt ['m.x_f__mutmut_1', 'm.x_f__mutmut_3',"
            + " 'm.x_f__mutmut_5'] of mutmut's listing, not ['m.x_f__mutmut_1',"
            + " 'm.x_f__mutmut_3', 'm.x_f__mutmut_5', 'm.x_f__mutmut_7']",
        ),
    ],
)
def test_each_fact_the_deal_rests_on_is_refused_by_name(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    mutmut_logger: logging.Logger,
    listing_move: _ListingMove,
    refusal: Prose,
) -> None:
    """A run calling its listing otherwise, or a listing gone, reshaped or filtered, is refused."""
    _ = mutmut_logger
    stand_ins = _stand_ins(_Release(), listing_move)
    monkeypatch.setattr(check_mutmut_witness, "import_module", stand_ins.__getitem__)
    monkeypatch.chdir(tmp_path)
    _ = (tmp_path / "pyproject.toml").write_text(_SCRATCH_PROJECT, encoding="utf-8")
    assert check_mutmut_witness.facts_refused(tmp_path) == [refusal]


# The preflight's words for the scratch project: mutmut's own, its selection and its words.
_PREFLIGHT = [
    *("--rootdir=.", "--tb=native", "-q", "-p", "no:randomly", "-p", "no:random-order"),
    *("tests/", "--no-header"),
]


@pytest.mark.parametrize(
    ("stats", "refusal"),
    [
        (
            _Stats(asks="run_tests"),
            "mutmut's stats run no longer asks the test runner's run_stats: no preflight runs",
        ),
        (_Stats(stop=None), "mutmut's stats run answered 1 ends with no exit, not exit 1"),
        (_Stats(stop=ExitStatus(2)), "mutmut's stats run answered 1 ends with exit 2, not exit 1"),
        (
            _Stats(added=(_STOP_WORD, CommandWord("--strict-markers"))),
            f"mutmut's stats run gives pytest {['--strict-markers', *_PREFLIGHT]} less -x,"
            + f" not the preflight's {_PREFLIGHT}",
        ),
        (
            _Stats(runs_pytest=False),
            f"mutmut's stats run gives pytest [] less -x, not the preflight's {_PREFLIGHT}",
        ),
    ],
    ids=["asked otherwise", "not stopped", "stopped otherwise", "a word added", "pytest not run"],
)
def test_each_fact_the_preflight_rests_on_is_refused_by_name(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    mutmut_logger: logging.Logger,
    stats: _Stats,
    refusal: Prose,
) -> None:
    """A stats run asking otherwise, not stopping at 1, or wording pytest otherwise is refused."""
    _ = mutmut_logger
    stand_ins = _stand_ins(_Release(), stats_run=stats)
    monkeypatch.setattr(check_mutmut_witness, "import_module", stand_ins.__getitem__)
    monkeypatch.chdir(tmp_path)
    _ = (tmp_path / "pyproject.toml").write_text(_SCRATCH_PROJECT, encoding="utf-8")
    assert check_mutmut_witness.facts_refused(tmp_path) == [refusal]


def test_a_stats_run_without_a_stop_word_holds(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, mutmut_logger: logging.Logger
) -> None:
    """A release whose stats run already lacks ``-x`` gives the preflight's words: no refusal."""
    _ = mutmut_logger
    stand_ins = _stand_ins(_Release(), stats_run=_Stats(added=()))
    monkeypatch.setattr(check_mutmut_witness, "import_module", stand_ins.__getitem__)
    monkeypatch.chdir(tmp_path)
    _ = (tmp_path / "pyproject.toml").write_text(_SCRATCH_PROJECT, encoding="utf-8")
    assert check_mutmut_witness.facts_refused(tmp_path) == []


def test_the_gate_prints_its_refusal_alone_after_mutmuts_stats_run(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capfd: pytest.CaptureFixture[Prose],
    mutmut_logger: logging.Logger,
) -> None:
    """Mutmut's stats run prints and hands stdout back, but the gate prints its refusal alone."""
    _ = mutmut_logger
    added = CommandWord("--strict-markers")
    stand_ins = _stand_ins(_Release(), stats_run=_Stats(added=(_STOP_WORD, added)))
    monkeypatch.setattr(check_mutmut_witness, "import_module", stand_ins.__getitem__)
    _ = (tmp_path / "pyproject.toml").write_text(_SCRATCH_PROJECT, encoding="utf-8")
    preflight = lane_selection(tmp_path)
    assert check() == ExitStatus(1)
    assert capfd.readouterr() == (
        f"check-mutmut-witness: mutmut's stats run gives pytest {[added, *preflight]} less -x,"
        + f" not the preflight's {preflight}\n",
        "",
    )


def test_a_lane_check_passing_a_short_tally_is_refused(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, mutmut_logger: logging.Logger
) -> None:
    """A tally check that passes the tally missing a run is a refused fact, not a pass."""
    _ = mutmut_logger

    def passing(_artifacts: Path, _mutants: Path, _line: Prose) -> Prose | None:
        return None

    monkeypatch.setattr(check_mutmut_witness, "import_module", _stand_ins(_Release()).__getitem__)
    monkeypatch.setattr(check_mutmut_witness, "python_witness_refusal", passing)
    monkeypatch.chdir(tmp_path)
    _ = (tmp_path / "pyproject.toml").write_text(_SCRATCH_PROJECT, encoding="utf-8")
    assert check_mutmut_witness.facts_refused(tmp_path) == [
        "the lane passes mutmut's own .meta with a run missing from the tally"
    ]
