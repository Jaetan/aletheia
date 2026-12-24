# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Hold that the pinned mutmut writes what the Python lane's witness and its checks read.

The witness (``tools/mutation_witness.py``) and the lane's checks of it
(``tools/mutation_python.py`` and ``tools/mutation_run.py``) read these facts
of mutmut's:

- ``run_tests`` names the mutant whose tests run in a ``mutant_name``
  parameter.
- mutmut's run looks ``collect_source_file_mutation_data`` up in its module as
  it runs, and that listing gives each mutant as its file's data, its name and
  its exit, which a shard's deal keeps every N-th of.
- A mutant's exit is kept in its source file's ``.meta`` under
  ``exit_code_by_key``.
- The exits 1, 0, 33, 34, 37 and 255 mean killed, survived, no tests, skipped,
  caught by the type check and timeout, and a mutant not yet checked has none.
- The progress line counts every mutant mutmut judged.
- The file log ``log_to_file`` turns on is ``mutants/mutmut-debug.log`` by
  default.
- The fork server's ``collect_stats`` asks the test runner's ``run_stats`` in
  its child, which the witness wraps with its preflight.
- mutmut's stats run stops the sweep with exit 1 where the runner answers 1,
  as the preflight's wrapper does on a finding.
- The words ``PytestRunner.run_stats`` hands pytest, less ``-x``, are the
  words of the preflight's run in the tree: mutmut's own, then the selection
  and the words the project's ``[tool.mutmut]`` names.
- The results command prints each mutant not killed as ``    <mutant>:
  <status>``, which the lane reads the mutants that ended their process from,
  and which names each mutant with no tests in its log.

Each is a fact about the mutmut release, so the gate runs when the pin in the
``[mutation]`` extra of ``python/pyproject.toml`` moves, or a reader of it or
the gate itself does (``tools/pin_scope.py``).

Each fact is shown by mutmut's own code, in a scratch project whose
``pyproject.toml`` names one empty source, turns the log on and names the
selection and the words its pytest runs take:

- The witness is installed on ``PytestRunner.run_tests``.
- The run's code is read for the listing's name, and the listing then dealt
  one shard of two of the project's mutants.
- A ``.meta`` that ``SourceFileMutationData.save`` writes and the line
  ``print_stats`` prints are read back by the lane's parser and its tally
  check, which must count each status, pass the tally of the three runs, and
  refuse it without one.
- mutmut's table is read for the six exits and none.
- ``setup_file_logging``'s file is looked for where the lane keeps it from.
- The code of ``ForkServerRunner.collect_stats`` is read for the ask of
  ``run_stats``.
- ``run_stats_collection`` is handed a runner whose stats run answers 1, and
  must exit 1.
- ``PytestRunner.run_stats`` runs with pytest's ``main`` held, and the words it
  was handed, less ``-x``, must be ``lane_selection``'s for the project.
- The results command runs over the saved ``.meta``, and must print a line per
  mutant not killed, a survivor and a mutant with no tests among them.

Exits 0 when every fact holds or nothing they rest on moved, 1 naming each
fact that no longer holds, and 2 when the venv has no mutmut to ask.
"""

from __future__ import annotations

import argparse
import contextlib
import inspect
import io
import logging
import sys
import tempfile
from importlib import import_module
from pathlib import Path
from types import SimpleNamespace
from typing import TYPE_CHECKING, cast
from unittest.mock import patch

from tools._common import emit, git_toplevel
from tools._progress import reporting
from tools.check_mutmut_operators import INSTALL_HINT, missing_mutmut
from tools.mutation_python import PYTHON_WITNESS_DIR, python_witness_refusal
from tools.mutation_run import MUTMUT_LOG, MutmutCounts, parse_mutmut
from tools.mutation_witness import (
    PROCESS_MAPS,
    TALLY_FILE,
    Deal,
    MutantName,
    ShardCount,
    ShardPlace,
    TestId,
    dealing,
    lane_selection,
    witnessed,
)
from tools.pin_scope import PinGate, gate_runs

from aletheia.common_types import ExitStatus, Prose

if TYPE_CHECKING:
    from collections.abc import Callable, Mapping
    from types import FunctionType

    from click import Group
    from mutmut.configuration import Config
    from mutmut.mutation.data import SourceFileMutationData
    from mutmut.runners.harness import PytestRunner
    from mutmut.workers.isolation import ForkServerRunner

    from tools._common import CommandWord
    from tools.mutation_witness import Lister

    # mutmut's listing: each mutant's file data, name and exit, and every file's data.
    type _MutmutListing = Lister[
        SourceFileMutationData, ExitStatus | None, Mapping[Prose, SourceFileMutationData]
    ]

# One mutant per exit the lane reads, and what mutmut must file each as.
_KILLED = MutantName("m.x_f__mutmut_1")
_SURVIVED = MutantName("m.x_f__mutmut_2")
_TIMED_OUT = MutantName("m.x_f__mutmut_3")
_EXITS: dict[MutantName, ExitStatus | None] = {
    _KILLED: ExitStatus(1),
    _SURVIVED: ExitStatus(0),
    _TIMED_OUT: ExitStatus(255),
    MutantName("m.x_f__mutmut_4"): ExitStatus(33),
    MutantName("m.x_f__mutmut_5"): ExitStatus(34),
    MutantName("m.x_f__mutmut_6"): ExitStatus(37),
    MutantName("m.x_f__mutmut_7"): None,
}
STATUSES: dict[ExitStatus | None, Prose] = {
    ExitStatus(1): Prose("killed"),
    ExitStatus(0): Prose("survived"),
    ExitStatus(255): Prose("timeout"),
    ExitStatus(33): Prose("no tests"),
    ExitStatus(34): Prose("skipped"),
    ExitStatus(37): Prose("caught by type check"),
    None: Prose("not checked"),
}
# What the lane's parser must read off the line mutmut prints for _EXITS.
_COUNTS = MutmutCounts(killed=1, survived=1, timeouts=1, skipped=1)
# What mutmut's results command must print for _EXITS: a line per mutant not
# killed, a survivor and one with no tests among them.
_RESULTS = Prose(
    "".join(f"    {name}: {STATUSES[code]}\n" for name, code in _EXITS.items() if name != _KILLED)
)
# The scratch project's configuration: its one source, which mutmut asks for,
# the lane's log setting, and the words and selection its pytest runs take.
_PYPROJECT = Prose(
    '[tool.mutmut]\nsource_paths = ["m.py"]\nlog_to_file = true\n'
    + 'pytest_add_cli_args = ["--no-header"]\n'
    + 'pytest_add_cli_args_test_selection = ["tests/"]\n'
)

# The test runner's method mutmut's stats run asks in the fork server's child,
# which the witness wraps with its preflight.
_STATS = "run_stats"

# The word stopping pytest at its first failure, which the preflight lifts.
_STOP = "-x"


def _printed_summary(by_path: Mapping[Prose, SourceFileMutationData]) -> Prose:
    """Return the progress line mutmut's own ``print_stats`` prints for ``by_path``."""
    stats = import_module("mutmut.stats")
    printed: list[Prose] = []

    def capture(text: Prose, *, force_output: bool = False) -> None:
        _ = force_output
        printed.append(text)

    print_stats = cast("Callable[..., None]", stats.print_stats)
    with patch.object(stats, "print_status", capture):
        print_stats(dict(by_path), force_output=True)
    return Prose("\n".join(printed))


def _tally(artifacts: Path, names: list[MutantName]) -> None:
    """Write the witness's tally as the runs of ``names`` leave it."""
    tally = artifacts / PYTHON_WITNESS_DIR / TALLY_FILE
    tally.parent.mkdir(parents=True, exist_ok=True)
    _ = tally.write_text("".join(f"{name}\n" for name in names), encoding="utf-8")


def _tally_check_refusals(artifacts: Path, mutants: Path, line: Prose) -> list[Prose]:
    """Return how the lane's tally check misjudges mutmut's own ``.meta`` and line.

    It must pass the tally of the three runs ``_EXITS`` names, and refuse the
    tally without one of them.
    """
    refusals: list[Prose] = []
    _tally(artifacts, [_KILLED, _SURVIVED, _TIMED_OUT])
    refusal = python_witness_refusal(artifacts, mutants, line)
    if refusal is not None:
        refusals.append(Prose(f"the lane refuses mutmut's own .meta and line: {refusal}"))
    _tally(artifacts, [_KILLED, _SURVIVED])
    if python_witness_refusal(artifacts, mutants, line) is None:
        refusals.append(
            Prose("the lane passes mutmut's own .meta with a run missing from the tally")
        )
    return refusals


# The listing mutmut's run calls, which a shard's deal wraps in mutmut's module.
_LISTING = "collect_source_file_mutation_data"


def _deal_refusals() -> list[Prose]:
    """Return how mutmut's run no longer takes the deal the witness makes of its listing.

    The run must name the listing as a global, looked up in its module when it
    runs, so the wrapper installed there is what it calls; and the listing,
    over the scratch project's ``.meta``, must give its mutants in the shape
    the deal reads, so dealing the first shard of two keeps every second name.
    """
    module = import_module("mutmut.__main__")
    refusals: list[Prose] = []
    run = cast("FunctionType | None", vars(module).get("_run"))
    if run is None or _LISTING not in run.__code__.co_names:
        refusals.append(
            Prose(f"mutmut's run does not look {_LISTING} up in its module: no shard is dealt")
        )
    listing = cast("_MutmutListing | None", vars(module).get(_LISTING))
    if listing is None:
        refusals.append(Prose(f"mutmut has no {_LISTING} for a shard's deal to wrap"))
        return refusals
    try:
        mutants, _ = dealing(listing, Deal(ShardPlace(1), ShardCount(2)))(mutant_names=())
    except (TypeError, ValueError) as exc:
        refusals.append(
            Prose(f"mutmut's listing no longer gives each mutant's data, name and exit: {exc!r}")
        )
        return refusals
    dealt = sorted(MutantName(name) for _, name, _ in mutants)
    wanted = sorted(_EXITS)[::2]
    if dealt != wanted:
        refusals.append(
            Prose(f"the first shard of two is dealt {dealt} of mutmut's listing, not {wanted}")
        )
    return refusals


def _answers_one(tests: list[TestId]) -> ExitStatus:
    """Answer a stats run of ``tests`` with 1, as one the preflight stopped does."""
    _ = tests
    return ExitStatus(1)


def _stats_refusals(scratch: Path) -> list[Prose]:
    """Return how mutmut's stats run no longer meets the preflight the witness wraps it with.

    The fork server's ``collect_stats`` must ask the test runner's ``run_stats``,
    read from its code; mutmut's stats run must stop the sweep with exit 1 where
    the runner answers 1; and the words ``PytestRunner.run_stats`` gives pytest
    from ``scratch``, less ``-x``, must be the preflight's.
    """
    refusals: list[Prose] = []
    fork_server = cast(
        "type[ForkServerRunner]", import_module("mutmut.workers.isolation").ForkServerRunner
    )
    inner = filter(inspect.iscode, fork_server.collect_stats.__code__.co_consts)
    asked = {name for code in inner for name in code.co_names}
    if _STATS not in asked:
        refusals.append(
            Prose(
                f"mutmut's stats run no longer asks the test runner's {_STATS}: no preflight runs"
            )
        )
    run_stats_collection = cast(
        "Callable[[SimpleNamespace], None]", import_module("mutmut.__main__").run_stats_collection
    )
    ended = Prose("no exit")
    # mutmut's output catcher hands sys.stdout back to sys.__stdout__ and
    # prints there, so both are held for the call and put back after it.
    quiet = io.StringIO()
    with patch.multiple(sys, stdout=quiet, __stdout__=quiet):
        try:
            run_stats_collection(SimpleNamespace(collect_stats=_answers_one))
        except SystemExit as stop:
            ended = Prose(f"exit {stop.code!r}")
    if ended != "exit 1":
        refusals.append(Prose(f"mutmut's stats run answered 1 ends with {ended}, not exit 1"))
    runner = cast("type[PytestRunner]", import_module("mutmut.runners.harness").PytestRunner)
    with patch("pytest.main", return_value=0) as pytest_main:
        _ = runner().run_stats(tests=[])
    call = pytest_main.call_args
    given = cast("list[CommandWord]", call.args[0]) if call else []
    words = [word for word in given if word != _STOP]
    wanted = lane_selection(scratch)
    if words != wanted:
        refusals.append(
            Prose(f"mutmut's stats run gives pytest {words} less -x, not the preflight's {wanted}")
        )
    return refusals


def _results_refusals() -> list[Prose]:
    """Refuse the results command printing, over the saved ``.meta``, other than ``_RESULTS``."""
    cli = cast("Group", import_module("mutmut.__main__").cli)
    printed = io.StringIO()
    with contextlib.redirect_stdout(printed):
        cli.main(["results"], prog_name="mutmut", standalone_mode=False)
    if printed.getvalue() == _RESULTS:
        return []
    return [Prose(f"mutmut's results command prints {printed.getvalue()!r}, not {_RESULTS!r}")]


def facts_refused(scratch: Path) -> list[Prose]:
    """Return each fact the venv's mutmut no longer holds, asked from ``scratch``.

    Raises ``ImportError`` where the venv has no mutmut.
    """
    refusals: list[Prose] = []
    runner = cast("type[PytestRunner]", import_module("mutmut.runners.harness").PytestRunner)
    try:
        _ = witnessed(runner.run_tests, scratch / "witness", PROCESS_MAPS)
    except TypeError as exc:
        refusals.append(Prose(f"the witness cannot install on PytestRunner.run_tests: {exc}"))

    table = cast(
        "Mapping[ExitStatus | None, Prose]", import_module("mutmut.stats").status_by_exit_code
    )
    refusals += [
        Prose(f"mutmut files exit {code} as {table[code]!r}, not {status!r}")
        for code, status in STATUSES.items()
        if table[code] != status
    ]

    (scratch / "mutants").mkdir()
    source_data = cast(
        "type[SourceFileMutationData]", import_module("mutmut.mutation.data").SourceFileMutationData
    )
    data = source_data(path="m.py")
    for name, code in _EXITS.items():
        data.exit_code_by_key[name] = code
    data.save()
    refusals += _deal_refusals()
    refusals += _results_refusals()
    refusals += _stats_refusals(scratch)
    line = _printed_summary({Prose("m.py"): data})
    counts = parse_mutmut(line)
    if counts != _COUNTS:
        refusals.append(Prose(f"the lane reads {counts} off mutmut's line {line!r}, not {_COUNTS}"))
    try:
        refusals += _tally_check_refusals(scratch / "artifacts", scratch / "mutants", line)
    except ValueError as exc:
        refusals.append(Prose(f"the lane cannot read mutmut's own .meta: {exc!r}"))

    config = cast("Callable[[], Config]", import_module("mutmut.configuration").config)()
    if config.log_to_file is not True:
        refusals.append(Prose("mutmut no longer reads log_to_file, so the lane's log is off"))
    setup = cast(
        "Callable[[], None]", import_module("mutmut.utils.logging_utils").setup_file_logging
    )
    setup()
    logging.getLogger("mutmut").debug("the witness facts gate")
    if not (scratch / "mutants" / MUTMUT_LOG).is_file():
        refusals.append(
            Prose(f"mutmut's file log is not mutants/{MUTMUT_LOG}, where the lane keeps it")
        )
    return refusals


def check() -> ExitStatus:
    """Ask the venv's mutmut, from a scratch project, for every fact and judge its answers."""
    with tempfile.TemporaryDirectory(prefix="mutmut-witness-") as directory:
        scratch = Path(directory)
        _ = (scratch / "pyproject.toml").write_text(_PYPROJECT, encoding="utf-8")
        _ = (scratch / "m.py").write_text("", encoding="utf-8")
        with contextlib.chdir(scratch):
            try:
                refusals = facts_refused(scratch)
            except ImportError as exc:
                if not missing_mutmut(exc):
                    raise
                emit(f"check-mutmut-witness: {INSTALL_HINT}")
                return ExitStatus(2)
            finally:
                logging.shutdown()
    for refusal in refusals:
        emit(f"check-mutmut-witness: {refusal}")
    return ExitStatus(1 if refusals else 0)


def main() -> ExitStatus:
    """Show the witness facts when the branch moves the mutmut pin or a reader of it."""
    _ = argparse.ArgumentParser(description=__doc__).parse_args()
    repo_root = git_toplevel()
    if not gate_runs(PinGate.MUTMUT_WITNESS, repo_root):
        return ExitStatus(0)
    return check()


if __name__ == "__main__":
    sys.exit(reporting(main, Prose("check-mutmut-witness")))
