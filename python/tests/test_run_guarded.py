# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""``tools._common.run_guarded``: a command stops when the process that started it dies.

Each case runs a driver process that starts a stand-in build through
``run_guarded``: a shell holding a scratch lock that every process it starts
inherits, the shape of ``cabal`` running ``shake``.  The driver is then killed
or interrupted, and the test reads whether the watched process and the lock
outlived it.

No case reads a clock.  The stand-in build blocks on a FIFO nothing ever
writes, so it ends only when something stops it; the build says it started
through another FIFO the test reads; and the test waits for the stop by
blocking on the lock every process of the build holds.  A stop that never
comes hangs the run, which is the run's own limit to report.
"""

from __future__ import annotations

import contextlib
import errno
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import textwrap
from pathlib import Path
from typing import TYPE_CHECKING, Literal, NamedTuple, Self, TypedDict, Unpack

import pytest
from _pytest_child import child_session, reported
from _stalling_output import stall_after_first_output
from _stand_in import never_written, stopped

from tools import _common, _watchdog
from tools._watchdog import Line, PatternText, Progress, Seconds, StepWatch

if TYPE_CHECKING:
    from collections.abc import Generator
    from types import TracebackType

    from _processes import CommandWord

    from tools._common import Descriptor
    from tools._determinism_guard import ProcessBytes

REPO_ROOT = Path(_common.__file__).resolve().parents[1]


class Build(NamedTuple):
    """A driver running a stand-in build, and what the build holds."""

    driver: subprocess.Popen[str]
    watched: int
    lock: Path


@contextlib.contextmanager
def _started(
    tmp_path: Path, *, handlers: bool, shell_body: str, grace_seconds: float = 10.0
) -> Generator[Build]:
    """Start a driver whose command takes the lock and runs ``shell_body``; kill what survives.

    ``shell_body`` writes the pid the test watches into ``{pid_file}``, a FIFO
    the test reads, and may block on ``{never}``.  The command holds the lock on
    descriptor 9, which every process it starts inherits.  The driver prints the
    guard's return code once ``run_guarded`` is left, however it is left: set
    when ``run_guarded`` waited for the guard, ``None`` when it did not.  With
    ``handlers`` the driver installs the restore handlers and, once inside
    ``communicate`` and once the command has written ``{ready}``, sends itself
    SIGTERM, so the handler always fires while ``run_guarded`` waits on output.
    """
    lock = tmp_path / "build.lock"
    pid_file = tmp_path / "watched.pid"
    ready = tmp_path / "ready"
    for fifo in (pid_file, ready):
        os.mkfifo(fifo)
    never = never_written(tmp_path)
    flock = shutil.which("flock")
    if flock is None:
        pytest.skip("flock(1) is not installed")
    body = f'exec 9>"{lock}"; {flock} 9; ' + shell_body.format(
        pid_file=f'"{pid_file}"', never=f'"{never}"', ready=f'"{ready}"'
    )
    script = textwrap.dedent(f"""
        import os
        import signal
        import subprocess
        from tools import _common, _watchdog
        guards = []
        class Recorded(subprocess.Popen):
            def __init__(self, *args, **kwargs):
                super().__init__(*args, **kwargs)
                guards.append(self)
            def communicate(self, *args, **kwargs):
                if {handlers}:
                    with open({str(ready)!r}) as started:
                        started.read()
                    os.kill(os.getpid(), signal.SIGTERM)
                return super().communicate(*args, **kwargs)
        subprocess.Popen = Recorded
        if {handlers}:
            _common.install_restore_handlers()
        try:
            _common.run_guarded(["sh", "-c", {body!r}], grace_seconds={grace_seconds!r})
        finally:
            print(guards[0].returncode if guards else "no guard", flush=True)
    """)
    with subprocess.Popen(
        [sys.executable, "-c", script],
        cwd=REPO_ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    ) as driver:
        watched = int(pid_file.read_text())
        try:
            yield Build(driver, watched, lock)
        finally:
            driver.kill()
            with contextlib.suppress(ProcessLookupError):  # gone already when the test passed
                os.kill(watched, signal.SIGKILL)


@pytest.mark.process(
    "the command's two streams share a pipe it inherits across the guard, and its status"
    + " crosses the guard's exit, so only a started command shows both pass through"
)
def test_the_status_and_the_merged_output_pass_through() -> None:
    """The exit status comes back, and stdout and stderr in the order written, as ``stdout``."""
    result = _common.run_guarded(["sh", "-c", "echo one; echo two >&2; echo three; exit 3"])
    assert (result.returncode, result.stdout, result.stderr) == (3, "one\ntwo\nthree\n", "")


@pytest.mark.process(
    "the command writes both streams through a descriptor it inherits across the guard,"
    + " so only a started command shows the file receiving them"
)
def test_output_sent_to_a_file_lands_in_the_file(tmp_path: Path) -> None:
    """A file handle given as ``output`` receives both streams, and the result carries none."""
    log = tmp_path / "out.log"
    with log.open("w") as logf:
        result = _common.run_guarded(["sh", "-c", "echo out; echo err >&2"], output=logf)
    assert (result.returncode, result.stdout) == (0, "")
    assert log.read_text() == "out\nerr\n"


@pytest.mark.process(
    "the command's input is the descriptor it inherits across the guard, so only a started"
    + " command shows it reads nothing while its caller's input is an open pipe"
)
def test_the_command_reads_no_input() -> None:
    """The command's input is empty even where the caller's is a pipe left open.

    A command in a process group that is not the terminal's foreground job
    stops when it reads the terminal; an open pipe stands in for it here,
    since the command would wait on it as long.
    """
    script = "from tools import _common; _common.run_guarded(['cat'])"
    with subprocess.Popen(
        [sys.executable, "-c", script], cwd=REPO_ROOT, stdin=subprocess.PIPE
    ) as driver:
        try:
            assert driver.wait() == 0
        finally:
            driver.kill()


@pytest.mark.process(
    "the guard, a process of its own, reads end-of-file on the inherited stop descriptor"
    + " and kills its own group, which only a started guard and command show"
)
def test_closing_the_stop_descriptor_stops_the_command(tmp_path: Path) -> None:
    """A closed write end behind ``stop_fd`` interrupts the command as the caller's death does.

    The command blocks until something stops it, so its return is the stop.
    """
    stop_read, stop_write = os.pipe()
    os.close(stop_write)
    try:
        result = _common.run_guarded(["cat", str(never_written(tmp_path))], stop_fd=stop_read)
    finally:
        os.close(stop_read)
    # A guard that stops its group ends in that group's SIGKILL, itself included.
    assert result.returncode == -signal.SIGKILL


class _GuardOptions(TypedDict):
    """The keywords ``run_guarded`` hands ``Popen`` when given no cwd, output or stop descriptor."""

    cwd: None
    stdin: Literal[-3]  # subprocess.DEVNULL
    stdout: Literal[-1]  # subprocess.PIPE
    stderr: Literal[-2]  # subprocess.STDOUT
    text: Literal[True]
    pass_fds: tuple[Descriptor]
    process_group: Literal[0]


class _Guard:
    """Stands in for the guard's process: it starts nothing and exits 0 with no output.

    Each descriptor it is handed must be open when the guard would start.
    """

    returncode: Literal[0] = 0

    def __init__(self, _command: list[CommandWord], **options: Unpack[_GuardOptions]) -> None:
        for fd in options["pass_fds"]:
            _ = os.fstat(fd)

    def __enter__(self) -> Self:
        return self

    def __exit__(
        self,
        _type: type[BaseException] | None,
        _value: BaseException | None,
        _traceback: TracebackType | None,
    ) -> None:
        return None

    def communicate(self) -> tuple[Literal[""], None]:
        """Return the empty output the stand-in command wrote."""
        return "", None


def test_no_descriptor_is_left_open(monkeypatch: pytest.MonkeyPatch) -> None:
    """Both ends of the guard's watch pipe are closed in the caller once ``run_guarded`` returns."""
    monkeypatch.setattr(_common.subprocess, "Popen", _Guard)
    fds = Path("/proc/self/fd")
    before = sorted(fds.iterdir())
    _ = _common.run_guarded(["true"])
    assert sorted(fds.iterdir()) == before


@pytest.mark.process(
    "a real signal ends the shell and the guard turns its wait status into its own exit"
    + " status, which only a started guard shows reaching the caller"
)
def test_a_command_a_signal_ended_reports_the_shell_status() -> None:
    """A command a signal ended reports 128 plus the signal number."""
    result = _common.run_guarded(["sh", "-c", "kill -TERM $$"])
    assert result.returncode == 128 + signal.SIGTERM


@pytest.mark.process(
    "the guard reads the process group the kernel started it in, so only a guard started"
    + " in its caller's group shows its refusal"
)
def test_the_guard_refuses_outside_a_group_of_its_own() -> None:
    """Started in its caller's group, the guard runs nothing rather than risk signalling it."""
    guard = REPO_ROOT / "tools" / "_guarded_run.py"
    watch_read, watch_write = os.pipe()
    try:
        result = subprocess.run(
            [sys.executable, str(guard), str(watch_read), "10", "sh", "-c", "echo ran"],
            capture_output=True,
            text=True,
            pass_fds=(watch_read,),
            check=False,
        )
    finally:
        os.close(watch_read)
        os.close(watch_write)
    assert result.returncode == 2
    assert result.stdout == ""
    assert "not the leader of its own process group" in result.stderr


@pytest.mark.process(
    "the kernel closes a killed caller's pipe end and the guard then stops the command's"
    + " group, which only a caller killed with SIGKILL and a running command show"
)
def test_a_killed_caller_stops_its_command(tmp_path: Path) -> None:
    """SIGKILL of the caller stops the command and frees its lock."""
    with _started(
        tmp_path, handlers=False, shell_body="echo $$ > {pid_file}; exec cat {never}"
    ) as build:
        build.driver.kill()
        _ = build.driver.wait()
        stopped(build.lock)


@pytest.mark.process(
    "SIGTERM reaches a caller process waiting on the guard, and only its exit status and"
    + " printout show it waited for the group's SIGKILL before leaving"
)
def test_an_interrupted_caller_waits_for_its_command(tmp_path: Path) -> None:
    """A restore handler's exit waits for the command's guard before the caller is gone.

    The handler's ``SystemExit`` leaves ``run_guarded`` while the command still
    blocks; the guard's return code, printed once ``run_guarded`` is left, is
    set only if ``run_guarded`` waited for the guard, which ends in its group's
    SIGKILL, before the exit propagated.
    """
    body = "echo $$ > {pid_file}; echo > {ready}; exec cat {never}"
    with _started(tmp_path, handlers=True, shell_body=body) as build:
        printed, _ = build.driver.communicate()
        assert build.driver.returncode == 128 + signal.SIGTERM
        assert printed.split() == [str(-signal.SIGKILL)], "the caller left before its guard"
        stopped(build.lock)


@pytest.mark.process(
    "a background process ignoring SIGINT outlives its shell's exit, so only a killed"
    + " caller and the group's real signals show the guard ends it with SIGKILL"
)
def test_a_command_that_ignores_the_interrupt_is_killed(tmp_path: Path) -> None:
    """What ignores the interrupt is killed once the command has exited."""
    body = '(trap "" INT; exec cat {never}) & echo $! > {pid_file}; wait'
    with _started(tmp_path, handlers=False, shell_body=body) as build:
        build.driver.kill()
        _ = build.driver.wait()
        stopped(build.lock)


@pytest.mark.process(
    "a command ignoring SIGINT still runs when a zero grace period ends, so only the"
    + " guard's real SIGKILL of the group after its caller is killed shows the lock freed"
)
def test_a_command_that_ignores_the_interrupt_is_killed_after_the_grace_period(
    tmp_path: Path,
) -> None:
    """A command still running once the grace period ends gets SIGKILL with its group.

    The period is zero, so the command, which ignores the interrupt and blocks
    until something stops it, is still running when it ends, whatever the
    machine's speed.
    """
    body = 'trap "" INT; echo $$ > {pid_file}; exec cat {never}'
    with _started(tmp_path, handlers=False, shell_body=body, grace_seconds=0.0) as build:
        build.driver.kill()
        _ = build.driver.wait()
        stopped(build.lock)


_COUNTED = PatternText(r"\[(?P<done>\d+)/(?P<total>\d+)\]")


@pytest.mark.process(
    "the command's output crosses the guard into the watchdog, so only a started command"
    + " shows its reports heard and its output copied into its file"
)
def test_a_watched_command_s_reports_are_heard_and_its_output_copied(tmp_path: Path) -> None:
    """Each report is heard in order, the file holds the whole output, the status passes through."""
    live = tmp_path / "step.log"
    heard: list[Line] = []
    with live.open("wb") as written:
        ran = _watchdog.run_watched(
            [
                _common.CommandWord("sh"),
                _common.CommandWord("-c"),
                _common.CommandWord("printf '[1/2] a\\nb\\n[2/2] c\\n'; exit 3"),
            ],
            cwd=None,
            stop_fd=None,
            watch=StepWatch(written, Progress(_COUNTED), heard.append),
        )
    assert (ran.returncode, ran.pumped.stalled, ran.pumped.reports) == (3, False, 2)
    assert heard == ["[1/2] a", "[2/2] c"]
    assert live.read_text(encoding="utf-8") == "[1/2] a\nb\n[2/2] c\n"


@pytest.mark.process(
    "how a Python child buffers what it prints is set when it starts, so only a started"
    + " child shows whether its output reaches the watchdog line by line"
)
def test_a_watched_python_child_writes_each_line_as_it_prints_it(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Through a pipe a Python child holds its prints in a block unless its output writes through.

    The sweep's own children run with the setting, so it is removed here first:
    the child has it only where the watchdog gives it.
    """
    monkeypatch.delenv("PYTHONUNBUFFERED", raising=False)
    live = tmp_path / "step.log"
    with live.open("wb") as written:
        ran = _watchdog.run_watched(
            [
                _common.CommandWord(sys.executable),
                _common.CommandWord("-c"),
                _common.CommandWord("import sys; print(sys.stdout.write_through)"),
            ],
            cwd=None,
            stop_fd=None,
            watch=StepWatch(written, Progress(_COUNTED), lambda _report: None),
        )
    assert ran.returncode == 0
    assert live.read_text(encoding="utf-8") == "True\n"


@pytest.mark.process(
    "pytest reads its root from its environment as it starts, so only a started session"
    + " shows the folder a step gives it is the one its tests use"
)
def test_a_watched_step_s_pytest_makes_its_folders_in_a_root_of_its_own(tmp_path: Path) -> None:
    """The step's pytest makes its test's folder in a fresh root, removed when the step ends.

    The root is not the one this test's own process was given.
    """
    child = tmp_path / "child"
    command = child_session(child)
    live = tmp_path / "step.log"
    with live.open("wb") as written:
        ran = _watchdog.run_watched(
            command,
            cwd=child,
            stop_fd=None,
            watch=StepWatch(written, Progress(_COUNTED), lambda _report: None),
        )
    assert ran.returncode == 0, live.read_text(encoding="utf-8")
    seen = reported(child)
    assert (seen.root.parent, seen.root.name.startswith("pytest-root-")) == (
        Path(tempfile.gettempdir()),
        True,
    )
    assert seen.test_folder.is_relative_to(seen.root)
    assert not seen.root.exists()
    assert str(seen.root) != os.environ.get(_common.PYTEST_ROOT_ENV)


@pytest.mark.process(
    "a stall is ended by the guard interrupting the command's group, so only a started"
    + " command, blocked on a pipe no one writes, shows it stopped and its output kept"
)
def test_a_watched_command_that_stalls_is_stopped_through_its_guard(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """After its first report the command blocks; past its deadline the guard stops it.

    What the command writes as it is stopped, its interrupt trap's line, is
    copied into its file too.

    The output is read for real, but the clock is the test's: the first wait
    is answered by the output itself, and every later one moves the clock by
    the wait it was given, so the deadline passes at once and nothing waits.
    """
    never = tmp_path / "never"
    os.mkfifo(never)
    stall_after_first_output(monkeypatch)
    live = tmp_path / "step.log"
    command = (
        "trap 'echo interrupted; exit 1' INT; " + f"printf '[1/2] parse\\n'; cat {never} & wait"
    )
    with live.open("wb") as written:
        ran = _watchdog.run_watched(
            [_common.CommandWord("sh"), _common.CommandWord("-c"), _common.CommandWord(command)],
            cwd=None,
            stop_fd=None,
            watch=StepWatch(written, Progress(_COUNTED, Seconds(60.0)), lambda _report: None),
        )
    assert ran.pumped.stalled
    assert ran.pumped.last_report == "[1/2] parse"
    # The guard ends its group with SIGKILL once the command has gone, itself included.
    assert ran.returncode == -signal.SIGKILL
    assert live.read_text(encoding="utf-8") == "[1/2] parse\ninterrupted\n"


def _release_readers(fifo: Path) -> bool:
    """Release whatever reads ``fifo`` or waits in its open; answer whether anything did.

    The open for writing never waits: with no reader it is refused, and
    otherwise it ends the reader's wait, its close then giving the reader
    end-of-file.
    """
    try:
        held = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
    except OSError as refused:
        if refused.errno == errno.ENXIO:
            return False
        raise
    os.close(held)
    return True


def _record_waits(monkeypatch: pytest.MonkeyPatch) -> list[list[Seconds | None]]:
    """Keep, for each output a watched run reads after this, the waits its reader is given.

    It wraps the output in place, so it comes after ``stall_after_first_output``;
    the first reader is the pump's, any later one the drain's after a stall.
    """
    stalling = _watchdog.watched_output
    waits: list[list[Seconds | None]] = []

    def recorded(out: Descriptor) -> _watchdog.Output:
        """Read ``out`` as the stalling output does, keeping each wait this reader is given."""
        output = stalling(out)
        given: list[Seconds | None] = []
        waits.append(given)

        def readable_within(wait: Seconds | None) -> bool:
            given.append(wait)
            return output.readable_within(wait)

        return _watchdog.Output(output.read, readable_within, output.now)

    monkeypatch.setattr(_watchdog, "watched_output", recorded)
    return waits


def _drain_on_a_clock(monkeypatch: pytest.MonkeyPatch) -> list[Descriptor]:
    """Make the reader of a watched run's output after the first read none of it, on a clock.

    It wraps the output in place, so it comes after ``stall_after_first_output``:
    the pump reads the output as that makes it, and the drain after a stall
    reads nothing, each wait moving a clock of its own by that wait.  What it
    returns holds, once the drain has begun, a copy of the output's descriptor,
    which reads the output's end once nothing else holds the output open.
    """
    stalling = _watchdog.watched_output
    readers: list[Descriptor] = []
    copies: list[Descriptor] = []

    def on_a_clock(out: Descriptor) -> _watchdog.Output:
        """Read ``out`` as the stalling output does for the pump, and not at all after it."""
        output = stalling(out)
        readers.append(out)
        if len(readers) == 1:
            return output
        copies.append(_common.Descriptor(os.dup(out)))
        clock = [output.now()]

        def waited(wait: Seconds | None) -> bool:
            assert wait is not None, "the drain waits the grace at most"
            clock[0] = Seconds(clock[0] + wait)
            return False

        return _watchdog.Output(output.read, waited, lambda: clock[0])

    monkeypatch.setattr(_watchdog, "watched_output", on_a_clock)
    return copies


def _entered(monkeypatch: pytest.MonkeyPatch) -> list[subprocess.Popen[ProcessBytes]]:
    """Keep each process entered after this as it is entered: a watched run's guard first."""
    started: list[subprocess.Popen[ProcessBytes]] = []

    def kept(process: subprocess.Popen[ProcessBytes]) -> subprocess.Popen[ProcessBytes]:
        """Enter ``process`` as ``Popen.__enter__`` does, by returning it, keeping it here too."""
        started.append(process)
        return process

    monkeypatch.setattr(subprocess.Popen, "__enter__", kept)
    return started


@pytest.mark.process(
    "what the command leaves in its group outlives the guard, which exits with the command,"
    + " so only a started command and its real group show the stall ending what is left"
)
@pytest.mark.parametrize("leaves", ["a member", "nothing"])
def test_a_stall_kills_what_the_command_left_in_its_group_once_the_guard_has_exited(
    leaves: Literal["a member", "nothing"], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A stall after the guard has exited kills what the command left in its group, if anything.

    The command reports and exits at once, leaving in the background a member
    that holds the output open and blocks opening a FIFO nothing writes, or
    leaving nothing; the guard exits with it and stops nothing.  The report
    waits for the guard to exit, so the stall always comes after it.
    """
    started = _entered(monkeypatch)

    def guard_exited(_report: Line) -> None:
        _ = started[0].wait()

    stall_after_first_output(monkeypatch)
    waits = _record_waits(monkeypatch)
    never = never_written(tmp_path)
    member = f"; cat {never} &" if leaves == "a member" else ""
    command = f"printf '[1/2] parse\\n'{member}"
    live = tmp_path / "step.log"
    try:
        with live.open("wb") as written:
            ran = _watchdog.run_watched(
                [
                    _common.CommandWord("sh"),
                    _common.CommandWord("-c"),
                    _common.CommandWord(command),
                ],
                cwd=None,
                stop_fd=None,
                watch=StepWatch(written, Progress(_COUNTED, Seconds(60.0)), guard_exited),
            )
    finally:
        outlived = _release_readers(never)
    assert ran.pumped.stalled
    # The guard exited with the command, so its status is the command's own.
    assert ran.returncode == 0
    assert not outlived, "the member blocked on the FIFO outlived the stall"
    assert waits[1:] == [[10.0]], "the drain reads the output's end at its first wait and stops"


@pytest.mark.process(
    "a guard can exit with its command just after the stall finds it running, so only a started"
    + " command and its real group show the grace's end killing what the command left"
)
def test_a_stall_kills_what_is_left_of_the_group_once_the_grace_has_passed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Once the grace has passed, what is left of the group is killed, whatever the guard did.

    The command reports and exits at once, leaving in the background a member
    that holds the output open and blocks opening a FIFO nothing writes, and
    the guard exits with it; at the stall the guard is found running, as one
    whose command ends just then is.  The drain reads none of the output, its
    wait moving a clock to the grace's end; the test then reads the output to
    its end, which comes once the killed member has gone.
    """
    started = _entered(monkeypatch)

    def guard_exited(_report: Line) -> None:
        _ = started[0].wait()
        monkeypatch.setattr(started[0], "poll", lambda: None)  # found running at the stall

    stall_after_first_output(monkeypatch)
    copies = _drain_on_a_clock(monkeypatch)
    never = never_written(tmp_path)
    live = tmp_path / "step.log"
    try:
        with live.open("wb") as written:
            ran = _watchdog.run_watched(
                [
                    _common.CommandWord("sh"),
                    _common.CommandWord("-c"),
                    _common.CommandWord(f"printf '[1/2] parse\\n'; cat {never} &"),
                ],
                cwd=None,
                stop_fd=None,
                watch=StepWatch(written, Progress(_COUNTED, Seconds(60.0)), guard_exited),
            )
        assert len(copies) == 1, "the drain began once"
        # The output ends once the killed member has gone, its open of the FIFO undone; a
        # kill that never comes hangs the read, which is the run's own limit to report.
        with os.fdopen(copies[0], "rb") as output:
            _ = output.read()
    finally:
        # Frees the member when the read above never ends.
        _ = _release_readers(never)
    assert ran.pumped.stalled
    # The guard exited with the command, so its status is the command's own.
    assert ran.returncode == 0


@pytest.mark.process(
    "a process in a session of its own is outside the group the guard and the stall stop,"
    + " so only a started command and its real session show the output still held"
)
def test_a_stall_reads_the_output_a_detached_process_holds_for_the_grace_at_most(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """After a stall the output is read until the guard's grace has passed, whoever holds it.

    The command starts a process that, once in a session of its own, makes the
    report and then holds the output open, reading a FIFO the test holds open,
    so the output does not end while the test runs; once interrupted, the
    command's shell writes a line.  The drain's first wait, of the whole grace,
    reads that line, and its next, of what is left of the grace, moves the
    test's clock to the grace's end.
    """
    held = tmp_path / "held"
    os.mkfifo(held)
    # Opened for reading and writing, the FIFO opens at once; its reader ends once this closes.
    holding = os.open(held, os.O_RDWR)
    stall_after_first_output(monkeypatch)
    waits = _record_waits(monkeypatch)
    detached = "printf '[1/2] parse\\n'; exec cat"
    command = f"trap 'echo interrupted; exit 1' INT; setsid sh -c \"{detached}\" < {held} & wait"
    live = tmp_path / "step.log"
    try:
        with live.open("wb") as written:
            ran = _watchdog.run_watched(
                [
                    _common.CommandWord("sh"),
                    _common.CommandWord("-c"),
                    _common.CommandWord(command),
                ],
                cwd=None,
                stop_fd=None,
                watch=StepWatch(written, Progress(_COUNTED, Seconds(60.0)), lambda _report: None),
            )
    finally:
        os.close(holding)
    assert ran.pumped.stalled
    assert live.read_text(encoding="utf-8") == "[1/2] parse\ninterrupted\n"
    assert waits[1:] == [[10.0, 10.0]], "after the pump, one reader waits the guard's 10 s grace"
