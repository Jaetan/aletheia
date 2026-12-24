# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The kill-route census of a Mull sweep.

Mull's SQLite report keeps, per mutant, the execution status, the exit
status and the test binary's own output. This reads from those what ended
each run, so that a kill by a test's assertion is told from one by the
kernel ending the process, a check the standard library runs in the mutation
build (debug mode's iterator and bounds checks, and its assertions), or a
fault: an end none of those names.
"""

from __future__ import annotations

import collections
import contextlib
import re
import sqlite3
from typing import TYPE_CHECKING, NamedTuple, NewType

from tools.mutation_report import KillRoute, MutantCount, Refusal, RouteCensus

from aletheia.common_types import ExitStatus

if TYPE_CHECKING:
    from pathlib import Path

    from tools.mutation_cpp_elements import MutantId

# Mull's execution statuses, as its SQLite report numbers them: a run whose
# tests all passed, and one the runner ended at the timeout. Either is the
# route by itself; every other status is read from the exit status and the
# captured output.
MULL_PASSED = 2
MULL_TIMEDOUT = 3
_ROUTE_BY_STATUS = {MULL_PASSED: KillRoute("survived"), MULL_TIMEDOUT: KillRoute("timeout")}

# Catch2's exit when an assertion failed and the run reached its end. A fatal
# signal inside a test case is raised again once Catch2 has reported it, so
# the process dies by the signal, which Mull records as no exit status (-1).
# The exit is the test's verdict where Mull kept none of the output: it reads
# each stream as UTF-8 and keeps nothing of one holding a byte that is not, so
# a failure report quoting raw input reaches the report empty.
CATCH2_TEST_FAILED = ExitStatus(42)

# Catch2 reports each failure as a block opened at the site's line and closed
# by the next block or rule. A fatal signal inside a test case is reported the
# same way, with the condition named, and is not the test's own verdict.
_FAILED_BLOCK = re.compile(
    r"^\S+:\d+: FAILED:\n.*?(?=^\S+:\d+: FAILED:|^-{10,}$|^={10,}$|\Z)",
    re.MULTILINE | re.DOTALL,
)
_FATAL_CONDITION = "due to a fatal error condition"
# The kernel ending the process, from the shim's own error path.
_KERNEL_ENDED = re.compile(r"^aletheia: ", re.MULTILINE)
# libstdc++ reports a failed check on stderr and aborts. Debug mode prints the
# header's path, the function under ``In function:``, then ``Error:`` and what
# the operation attempted, wrapped over lines up to a blank one; the
# lightweight assertions print one line naming the header, the function and
# the expression that failed.
_LIBSTDCXX_CHECK = re.compile(
    r"^In function:\n[\s\S]*?^Error: ([\s\S]+?)\n\n|^\S+:\d+: .*: Assertion '([^']*)' failed\.$",
    re.MULTILINE,
)
# What a check refused is read down to the invariant, dropping the values it
# refused them for: debug mode prints an index and a size into its sentence,
# and those come from the test data, so a fixture the suite feeds differently
# would reword a recorded row without any claim having changed. Every message
# the library produces carries its values last, after the invariant, and an
# assertion's expression carries none, so the text up to the first number is
# the claim: a subscript refusal reads the same whichever index tripped it.
_CHECK_VALUES = re.compile(r"\s*\d.*\Z", re.DOTALL)

# The routes a kill is read by, in the order a run's output is read for
# them: a test's assertion first, since that is the one the suite would give
# without any instrument.
KILL_ROUTES = tuple(
    KillRoute(route) for route in ("test", "kernel", "check", "fault", "timeout", "survived")
)


# One of Mull's execution statuses, and what a test binary wrote to a stream, as
# Mull's SQLite report holds them.
ExecutionStatus = NewType("ExecutionStatus", int)
CapturedOutput = NewType("CapturedOutput", str)


class MutantRun(NamedTuple):
    """What Mull's report keeps of one leg's run of one mutant.

    The runner's execution status, the process's exit status, and what the
    test binary wrote to each stream.
    """

    execution_status: int
    exit_status: ExitStatus
    stdout: str
    stderr: str


def kill_route(run: MutantRun) -> KillRoute:
    """Read what ended one leg's run of one mutant.

    ``test``: an assertion failed, whatever ended the process after it, and
    Catch2's failure exit says so where the output is gone;
    ``kernel``: the kernel ended the process from its own error path;
    ``check``: a check the standard library runs in the mutation build ended
    it, at the read or the subscript it refused; ``fault``: nothing above
    named what ended the process;
    ``timeout``: the runner ended it; ``survived``: every test passed. A block
    Catch2 reports for an exception a test did not expect is an assertion's
    kill here: the behaviour is defined and the test reported it.
    """
    if run.execution_status in _ROUTE_BY_STATUS:
        return _ROUTE_BY_STATUS[run.execution_status]
    if run.exit_status == CATCH2_TEST_FAILED or any(
        _FATAL_CONDITION not in block[0] for block in _FAILED_BLOCK.finditer(run.stdout)
    ):
        return KillRoute("test")
    if _KERNEL_ENDED.search(run.stderr):
        return KillRoute("kernel")
    if _LIBSTDCXX_CHECK.search(run.stderr):
        return KillRoute("check")
    return KillRoute("fault")


class Ending(NamedTuple):
    """How one leg's run of one mutant ended: its route, and what the check refused.

    ``refused`` is the invariant the standard library's check reported, the
    one the read or the subscript would have broken. It is empty for every
    other route. The values a check was refused for are not part of it, for
    the reason at ``_CHECK_VALUES``.
    """

    route: KillRoute
    refused: Refusal


def lane_endings(sqlite_path: Path) -> dict[MutantId, Ending]:
    """Read each mutant's ending from one leg's SQLite report."""
    with contextlib.closing(sqlite3.connect(sqlite_path)) as conn:
        rows: list[
            tuple[
                MutantId, ExecutionStatus, ExitStatus, CapturedOutput | None, CapturedOutput | None
            ]
        ] = conn.execute(
            "SELECT mutant_id, execution_status, exit_status, stdout, stderr FROM mutant"
        ).fetchall()
    return {
        mutant_id: _ending(MutantRun(status, exit_status, stdout or "", stderr or ""))
        for mutant_id, status, exit_status, stdout, stderr in rows
    }


def _ending(run: MutantRun) -> Ending:
    route = kill_route(run)
    if route != "check":
        return Ending(route, Refusal(""))
    check = _LIBSTDCXX_CHECK.search(run.stderr)
    refused = (check.group(1) or check.group(2) or "") if check else ""
    return Ending(route, Refusal(_CHECK_VALUES.sub("", " ".join(refused.split()))))


def lane_routes(sqlite_path: Path) -> dict[MutantId, KillRoute]:
    """Read each mutant's route from one leg's SQLite report."""
    return {mutant: ending.route for mutant, ending in lane_endings(sqlite_path).items()}


def merge_endings(legs: list[dict[MutantId, Ending]]) -> RouteCensus:
    """Count the mutants by route over the legs' endings, as ``merge_routes`` does."""
    return merge_routes([{m: ending.route for m, ending in leg.items()} for leg in legs])


def merge_routes(legs: list[dict[MutantId, KillRoute]]) -> RouteCensus:
    """Count the mutants by route over the legs' routes.

    The slices are disjoint, so every mutant ends in one leg and the merge is
    the count of the legs' endings by route.
    """
    counts: collections.Counter[KillRoute] = collections.Counter()
    ids = {mutant for leg in legs for mutant in leg}
    for mutant in ids:
        routes = {leg[mutant] for leg in legs if mutant in leg}
        counts[next(route for route in KILL_ROUTES if route in routes)] += 1
    return {route: MutantCount(counts[route]) for route in KILL_ROUTES}
