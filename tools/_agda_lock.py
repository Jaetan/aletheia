# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The repo-wide single-Agda lock.

Every Agda-invoking tool acquires this one exclusive lock before it touches
Agda over the source tree: the check-properties driver, the warm IWYU
process (whose `--apply` rewrites sources) and the staleness gate (which
edits and reverts them).  It enforces the project's standing "one agda at a
time, under its heap cap" rule and closes the read-during-write race: a
second Agda operation must not read a file another holds rewritten and draw
a verdict from it.

Crash-safe BY CONSTRUCTION: the lock is an `flock` on an open fd, which the
kernel releases when the holder exits for ANY reason -- including SIGKILL or a
host crash -- so a crashed holder never leaves the tree locked.  The PID
written into the file is purely diagnostic (it names the live holder in the
contention message).  Release rides the context manager's `finally` (normal
exit, or the SIGINT/SIGTERM `sys.exit` from `install_restore_handlers`).
"""

from __future__ import annotations

import contextlib
import errno
import fcntl
import os
import sys
from typing import TYPE_CHECKING, NewType

from tools._common import Descriptor, git_toplevel

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Generator
    from pathlib import Path

_AGDA_LOCK_NAME = ".agda-tree.lock"

# A process's number, and what the lock file gives where it holds none.
ProcessId = NewType("ProcessId", int)
_NO_PID = ProcessId(-1)


def _agda_lock_path() -> Path:
    """Return the repo-root sentinel path for the single-Agda lock."""
    return git_toplevel() / _AGDA_LOCK_NAME


def process_alive(pid: ProcessId) -> bool:
    """Return True if `pid` names a live process (signal-0 probe)."""
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True  # exists, owned by another user
    return True


def _read_lock_pid(fd: Descriptor) -> ProcessId:
    """Read the PID recorded in the lock file (for the contention message)."""
    try:
        _ = os.lseek(fd, 0, os.SEEK_SET)
        text = os.read(fd, 32).decode(errors="replace").strip()
    except OSError:
        return _NO_PID
    try:
        return ProcessId(int(text))
    except ValueError:
        return _NO_PID


def _describe_lock_holder(pid: ProcessId) -> Prose:
    """Name the holder of a lock this process failed to take.

    A held flock has a live holder by construction, so a recorded pid that is
    not running is never a stale lock: the holder may be a process the recorded
    one handed its descriptor to, or a holder that has taken the lock and not
    yet written its pid.
    """
    if pid <= 0:
        return Prose("held by a live process; no pid recorded")
    if process_alive(pid):
        return Prose(f"pid {pid}, alive")
    return Prose(f"held by a live process; the recorded pid {pid} is not running")


def _acquire_agda_lock(*, wait: bool) -> Descriptor | None:
    """Acquire the repo-wide Agda lock via flock.

    When a live tool holds it: with ``wait`` the caller blocks until the holder
    releases, saying so once on stderr with the holder's pid; without it the
    tool exits with that message instead, so an interactive sweep started over
    a running one fails at once rather than queueing behind it.

    Returns the held fd (closed by `agda_tree_lock` to release), or None when the
    filesystem cannot lock -- in which case the tool proceeds unlocked rather
    than blocking all Agda tooling on a missing kernel feature.
    """
    path = _agda_lock_path()
    fd = Descriptor(os.open(path, os.O_CREAT | os.O_RDWR, 0o644))
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        holder = _describe_lock_holder(_read_lock_pid(fd))
        if wait:
            _ = sys.stderr.write(
                f"waiting for {_AGDA_LOCK_NAME}, held by another Agda tool ({holder})...\n"
            )
            sys.stderr.flush()
            fcntl.flock(fd, fcntl.LOCK_EX)
        else:
            os.close(fd)
            message = (
                f"another Agda tool holds {_AGDA_LOCK_NAME} ({holder}); "
                + "refusing to start a concurrent Agda op -- wait for it to finish "
                + "(this guards the read-during-write prune race)."
            )
            sys.exit(message)
    except OSError as exc:
        os.close(fd)
        if exc.errno in (errno.ENOLCK, errno.ENOSYS, errno.EOPNOTSUPP):
            _ = sys.stderr.write(
                f"warning: {path} does not support flock ({exc}); "
                + "proceeding without the single-Agda lock\n"
            )
            return None
        raise
    _ = os.ftruncate(fd, 0)
    _ = os.write(fd, f"{os.getpid()}\n".encode())
    return fd


@contextlib.contextmanager
def agda_tree_lock(*, wait: bool = False) -> Generator[None]:
    """Hold the exclusive repo-wide "one Agda process at a time" lock.

    Wrap any Agda-invoking tool body in this.  Acquires the lock, aborting with
    a message naming the live holder unless ``wait`` asks to queue behind it;
    the `finally` closes the fd, which frees the `flock`.  See the module's
    docstring for the crash-safety rationale.
    """
    fd = _acquire_agda_lock(wait=wait)
    try:
        yield
    finally:
        if fd is not None:
            with contextlib.suppress(OSError):
                os.close(fd)  # closing the fd releases the flock
