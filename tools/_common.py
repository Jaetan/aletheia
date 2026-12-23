# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Shared helpers for the Aletheia developer tooling (the tools/ package).

Centralises the small boilerplate that several gate scripts would otherwise
duplicate -- stdout emission, content hashing, subprocess invocation, git
metadata, timestamps, artifact directories -- so each lives in exactly one
place.  Imported as ``from tools._common import ...``; the tools are invoked
as ``python -m tools.X`` (see ``tools/__init__.py``).

This module imports nothing outside the standard library and the ``aletheia``
package, which itself depends on nothing, and must not.  The pre-commit hook
runs ``tools.run_ci --fast`` under its own interpreter rather than the
project's virtual environment, and ``run_ci`` reaches here through
``tools/_ci_steps.py``; a third-party import at this depth turns every commit
into a traceback on a machine whose bare interpreter lacks the package.
``tools/__init__.py`` puts the library's source on that interpreter's path.  A
helper that needs one belongs in a module only the gates that use it import,
as the ratchet record reader does in ``tools/_ratchet.py``.
"""

from __future__ import annotations

import argparse
import atexit
import contextlib
import errno
import fcntl
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from datetime import UTC, date, datetime, time
from pathlib import Path
from typing import TYPE_CHECKING, Literal, NewType

if TYPE_CHECKING:
    from collections.abc import Callable, Generator, Iterable, Iterator, Mapping, Sequence
    from concurrent.futures import Executor
    from typing import IO

    from _typeshed import SupportsItems


# A path relative to the repository root, spelled as git prints it: `git ls-files`
# and `git diff --name-only` both use this spelling, and only a git listing mints one.
RelPath = NewType("RelPath", str)

# A gate's name as its messages print it, such as check-action-pins.
GateName = NewType("GateName", str)
# A binding's name, as the lanes, the records and the reports spell it: ``go``.
BindingName = NewType("BindingName", str)

# What a TOML document holds at a key, as tomllib hands it back: a string, a
# number, a boolean, a date or time, an array or a table, nested without bound.
TomlString = NewType("TomlString", str)
TomlInteger = NewType("TomlInteger", int)
TomlFloat = NewType("TomlFloat", float)
type TomlValue = (
    TomlString
    | TomlInteger
    | TomlFloat
    | bool
    | datetime
    | date
    | time
    | list[TomlValue]
    | dict[TomlString, TomlValue]
)
type TomlTable = dict[TomlString, TomlValue]

# How many calls a pool may run at once.
WorkerCount = NewType("WorkerCount", int)

# The GHC runtime option every run whose count is a gate passes: it turns the
# runtime's idle-time collector off.  That collection runs once the process has
# idled long enough and allocates in the kernel's heap (808 bytes a time,
# measured), so a count of the kernel's allocation or of a run's instructions
# would otherwise rest on how long the process happened to idle.
COUNTED_RTS_OPTS = "-I0"

# A variable's name and value in a process's environment, and one word of a command line.
EnvName = NewType("EnvName", str)
EnvValue = NewType("EnvValue", str)
CommandWord = NewType("CommandWord", str)
# A command line's help text, as argparse prints it.
HelpText = NewType("HelpText", str)
# A line a command printed, with the end it printed.
OutputLine = NewType("OutputLine", str)
# An open file descriptor of this process; how long an interrupted command has before SIGKILL;
# the status a process ended with.
Descriptor = NewType("Descriptor", int)
GraceSeconds = NewType("GraceSeconds", float)
ProcessStatus = NewType("ProcessStatus", int)


# What builds the executor a tool runs its concurrent calls on, given how many
# may run at once: a thread pool in a run, and in a test an executor that runs
# each call on the test's own thread, since a test starts no thread.
type ExecutorFactory = Callable[[WorkerCount], Executor]

# The compilers every C++ tree of the sweep is configured with: clang-23, the
# supported toolchain, pinned rather than left to whatever cc resolves to.
CPP_COMPILERS = "-DCMAKE_C_COMPILER=clang-23 -DCMAKE_CXX_COMPILER=clang++-23"
# The sweep's steps whose output steps registered in more than one module read:
# the build, which writes the library and the generated code, the configure of
# the C++ test tree, which fetches the C++ dependencies' sources, the build of
# that tree, and the build of each crate's tests, which fetches the crates they
# resolve.
BUILD_STEP = GateName("build")
REPRODUCIBLE_BUILD_STEP = GateName("check-reproducible-build")
CPP_CONFIGURE_STEP = GateName("cpp configure")
CPP_BUILD_STEP = GateName("cpp build")
CARGO_TEST_BUILD_STEP = GateName("cargo build (tests)")
EXCEL_CARGO_TEST_BUILD_STEP = GateName("cargo build (tests, excel crate)")
# The tests that read a compile database of the C++ binding, the one the
# cpp-database lane's configure writes: the reply-place gate's C++ reader, and
# the gate run whole by the Go and Rust readers' tests.  run_ci runs them in
# that lane.
CPP_DATABASE_TESTS = (
    "tests/test_check_limits_parity_reply_cpp_calls.py",
    "tests/test_check_limits_parity_reply_cpp_reads.py",
    "tests/test_check_limits_parity_reply_cpp_rows.py",
    "tests/test_check_limits_parity_reply_cpp_tables.py",
    "tests/test_check_limits_parity_reply_cpp_words.py",
    "tests/test_check_limits_parity_reply_go_breaches.py",
    "tests/test_check_limits_parity_reply_rust_breaches.py",
)
# What every run of the whole Python suite passes pytest, from python/: the
# cross-CLI parity harness and the tests reading the C++ compile database are
# left out, since run_ci runs each in the C++ lane that makes what it needs,
# and the property tests draw the ``ci`` hypothesis profile that
# python/tests/_hypothesis_profiles.py registers.
PYTEST_SUITE_ARGS = (
    "tests/",
    "--ignore=tests/test_cli_parity.py",
    *(f"--ignore={test}" for test in CPP_DATABASE_TESTS),
    "--hypothesis-profile=ci",
)


def match_paren_content(text: str, start: int) -> str | None:
    """Return the content from ``start`` up to its matching close parenthesis.

    ``start`` is the index just past an opening ``(`` (depth already 1).  Scans
    forward tracking nested parentheses and returns the substring up to (but not
    including) the ``)`` that closes the opener.  Returns None when the parens
    are unbalanced (the run reaches the end of ``text`` first).  Shared by the
    Agda import parser and scanner to locate ``using``/``renaming`` clause bodies.
    """
    depth = 1
    i = start
    while i < len(text) and depth > 0:
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return text[start:i]
        i += 1
    return None


def split_top_level_semicolons(content: str) -> list[str]:
    """Split an Agda ``using``/``renaming`` clause body on top-level ``;``.

    Walks ``content`` character by character, tracking parenthesis depth, and
    cuts on every ``;`` seen at depth 0 (so a ``;`` nested inside ``(...)`` --
    e.g. a mixfix argument grouping -- never splits a name).  Each resulting
    segment is stripped; empty segments are dropped.  Used by the
    grammar-complete open detector (``tools._agda_opens``) to split a
    ``using``/``renaming`` clause into its individual names.
    """
    parts: list[str] = []
    depth = 0
    buf: list[str] = []
    for ch in content:
        if ch == "(":
            depth += 1
            buf.append(ch)
        elif ch == ")":
            depth -= 1
            buf.append(ch)
        elif ch == ";" and depth == 0:
            item = "".join(buf).strip()
            if item:
                parts.append(item)
            buf = []
        else:
            buf.append(ch)
    item = "".join(buf).strip()
    if item:
        parts.append(item)
    return parts


def emit(message: str = "") -> None:
    """Write one line to stdout, the gate scripts' human-readable result channel.

    A single chokepoint for tool output: keeps bare ``print`` out of the package
    (ruff ``T201``) while still sending results to stdout exactly as ``print``
    would.  Use this for normal output; diagnostics go to ``sys.stderr``.

    Flushes per line: gate output is read live through pipes (the pre-push
    hook, CI), where block buffering would otherwise hold lines back until the
    buffer fills or the process exits.
    """
    _ = sys.stdout.write(message + "\n")
    sys.stdout.flush()


def write_workflow_line(line: str) -> None:
    """Write one ``NAME=value`` line where a workflow's later steps read it.

    Appended to the file ``GITHUB_ENV`` names, so a step's condition can read
    it; written to stdout where the environment names none, so a reader at a
    terminal sees the same line.  The scope questions the lanes ask ahead of
    their toolchains answer through this.
    """
    github_env = os.environ.get("GITHUB_ENV")
    if github_env:
        with Path(github_env).open("a", encoding="utf-8") as handle:
            _ = handle.write(f"{line}\n")
    else:
        _ = sys.stdout.write(f"{line}\n")


def sha256_file(path: Path) -> str:
    """Return the hex SHA-256 of ``path``, read in fixed-size chunks."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def now_iso() -> str:
    """Return the current UTC time as a timezone-aware ISO-8601 string."""
    return datetime.now(UTC).isoformat()


# The bindings a compiler builds, one of which each run of a per-binding gate checks.
type CompiledBinding = Literal["go", "cpp", "rust"]
COMPILED_BINDINGS: tuple[CompiledBinding, ...] = ("go", "cpp", "rust")


class BindingOptions(argparse.Namespace):
    """What the command line of a per-binding gate asks for."""

    binding: CompiledBinding


def binding_parser(description: HelpText) -> argparse.ArgumentParser:
    """Return a gate's parser of ``--binding``, which refuses any but a compiled binding."""
    parser = argparse.ArgumentParser(description=description)
    _ = parser.add_argument("--binding", choices=COMPILED_BINDINGS, required=True)
    return parser


def find_executable(name: str) -> str:
    """Return the absolute path of ``name`` on PATH, raising if it is absent.

    Resolving to a full path keeps subprocess calls clear of ruff ``S607``
    (starting a process with a partial executable path).
    """
    resolved = shutil.which(name)
    if resolved is None:
        message = f"required executable not found on PATH: {name}"
        raise RuntimeError(message)
    return resolved


# The shim's cabal project, whose `with-compiler:` line names the GHC that
# builds the kernel library and whose `gcc-location:` line names the C compiler
# that compiles its C, and each line's form.
SHIM_PROJECT = RelPath("haskell-shim/cabal.project")
type ShimCompilerField = Literal["with-compiler", "gcc-location"]
_SHIM_COMPILER_LINES = {
    "with-compiler": re.compile(r"^\s*with-compiler:\s*(ghc-[0-9][0-9.]*)\s*$", re.MULTILINE),
    "gcc-location": re.compile(r"^\s*gcc-location:\s*(\S+)\s*$", re.MULTILINE),
}


def _shim_compiler(field: ShimCompilerField) -> CommandWord:
    """Return the compiler the shim's project gives ``field``, raising unless one line gives it."""
    text = (Path(__file__).resolve().parents[1] / SHIM_PROJECT).read_text(encoding="utf-8")
    found = [line[1] for line in _SHIM_COMPILER_LINES[field].finditer(text)]
    if len(found) != 1:
        message = f"{SHIM_PROJECT} names {len(found)} `{field}:` lines of its form, not one"
        raise RuntimeError(message)
    return CommandWord(found[0])


def shim_ghc() -> CommandWord:
    """Return the GHC the shim's project names, ``ghc-<version>``.

    Every tool asking which GHC built the kernel reads it here, never the
    ``ghc`` the search path holds, which may be another.  Raises unless the
    project names exactly one.
    """
    return _shim_compiler("with-compiler")


def shim_c_compiler() -> CommandWord:
    """Return the C compiler the shim's project names, which compiles the kernel's C."""
    return _shim_compiler("gcc-location")


def shim_ghc_pkg() -> CommandWord:
    """Return the ghc-pkg of the GHC the shim's project names, ``ghc-pkg-<version>``."""
    return CommandWord("ghc-pkg-" + str.removeprefix(shim_ghc(), "ghc-"))


def run_capture(
    cmd: Sequence[str],
    *,
    cwd: Path | None = None,
    check: bool = False,
    env: SupportsItems[str, str] | None = None,
    errors: Literal["strict", "surrogateescape"] = "strict",
) -> subprocess.CompletedProcess[str]:
    """Run ``cmd`` in text mode, capturing stdout and stderr.

    A thin wrapper over ``subprocess.run`` with the project's standard options.
    ``cmd[0]`` should be an absolute path (see ``find_executable``).  ``env``
    replaces the whole environment, as ``subprocess.run`` does, so a caller
    adding one variable passes ``os.environ | {...}``.  It is read through its
    items alone, whose key is covariant where ``Mapping``'s is not, so an
    environment keyed by ``EnvName`` passes as ``os.environ`` does.  ``errors``
    says how a byte that is not UTF-8 reads: refused, or kept as a file name
    keeps it, for a caller that reads paths.
    """
    variables = None if env is None else dict(env.items())
    return subprocess.run(
        cmd, capture_output=True, text=True, errors=errors, cwd=cwd, check=check, env=variables
    )


def run_guarded(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    output: int | IO[str] = subprocess.PIPE,
    stop_fd: int | None = None,
    grace_seconds: float = 10.0,
) -> subprocess.CompletedProcess[str]:
    """Run ``cmd``, its stderr merged into its stdout, stopping it when this process dies.

    ``cmd`` runs under ``tools/_guarded_run.py`` in a process group of its own,
    which the guard interrupts once this process closes the pipe's write end or
    dies, SIGKILL included (see that script).  An exception here, such as the
    ``SystemExit`` a restore handler raises on SIGINT or SIGTERM, closes the
    write end and waits for the group to stop before it propagates.
    ``stop_fd``, the read end of a pipe whose write end the caller holds,
    stops the command too once that write end is closed: how a caller stops
    commands other threads are waiting on.  The merged output goes to
    ``output``, a file or the default pipe, whose text comes back as the
    result's ``stdout`` with ``stderr`` empty, as ``run_streaming`` returns
    it.  The command reads no input, since a process group that is not the
    terminal's foreground job stops when it reads the terminal.
    ``grace_seconds`` is how long an interrupted command has to exit before
    its group gets SIGKILL.
    """
    watch_read, watch_write = os.pipe()
    watched = (watch_read,) if stop_fd is None else (watch_read, stop_fd)
    try:
        proc = subprocess.Popen(
            under_the_guard(
                [CommandWord(word) for word in cmd],
                tuple(map(Descriptor, watched)),
                GraceSeconds(grace_seconds),
            ),
            cwd=cwd,
            stdin=subprocess.DEVNULL,
            stdout=output,
            stderr=subprocess.STDOUT,
            text=True,
            pass_fds=watched,
            process_group=0,
        )
    finally:
        os.close(watch_read)
    # Leaving the block waits for the guard, at most 0.25 s on KeyboardInterrupt, and so for the
    # group once the guard has stopped it.
    with proc:
        try:
            collected: str | None = proc.communicate()[0]
        finally:
            os.close(watch_write)  # end-of-file for the guard: stop the group if it runs
    return subprocess.CompletedProcess(cmd, proc.returncode, collected or "", "")


def under_the_guard(
    cmd: Sequence[CommandWord], watched: tuple[Descriptor, ...], grace: GraceSeconds
) -> list[CommandWord]:
    """Return the command line that runs ``cmd`` under ``tools/_guarded_run.py``."""
    guard = Path(__file__).with_name("_guarded_run.py")
    watch_list = CommandWord(",".join(map(str, watched)))
    return [
        CommandWord(sys.executable),
        CommandWord(str(guard)),
        watch_list,
        CommandWord(str(grace)),
        *cmd,
    ]


def run_streaming(
    cmd: Sequence[str],
    *,
    cwd: Path | None = None,
    env: SupportsItems[str, str] | None = None,
    sink: Callable[[str], object] | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run ``cmd``, emitting each output line as it arrives and returning the whole.

    ``run_capture`` holds a child's output until the child exits, so a command
    killed by a wall clock -- a CI job's ``timeout-minutes``, a host reboot --
    takes its entire log with it, and while it runs there is no way to tell
    progress from a hang.  This helper writes every line out as the child
    produces it and accumulates the same text in the returned
    ``CompletedProcess``, so the caller parses what it always parsed.

    stderr is merged into stdout: interleaving is what makes a progress line
    and the diagnostic that follows it legible in one stream, and the returned
    object carries the merged text as ``stdout`` with ``stderr`` empty.

    ``sink`` receives one call per line, newline included (default: write to
    stderr and flush, which is where this package's own progress goes).  The
    child's environment, ``env`` read as ``run_capture`` reads it, gains
    ``PYTHONUNBUFFERED=1``: a Python child block
    buffers its stdout when it is a pipe rather than a terminal, which would
    defeat the whole point for a line this side flushes diligently.

    Text mode is what carries a progress bar: under universal newlines a bare
    carriage return ends a line, so a tool that redraws one line in place is
    read as a line per redraw rather than as one line at the end.  Both tools
    on the mutation lane draw one (mutmut a spinner, mull-runner a bar).
    """
    write_line = sink if sink is not None else _emit_progress
    child_env = (dict(env.items()) if env is not None else os.environ.copy()) | {
        "PYTHONUNBUFFERED": "1"
    }
    lines: list[OutputLine] = []
    with subprocess.Popen(
        cmd,
        cwd=cwd,
        env=child_env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        bufsize=1,
    ) as proc:
        for line in lines_of(proc.stdout):
            lines.append(line)
            _ = write_line(line)
        returncode = proc.wait()
    return subprocess.CompletedProcess(cmd, returncode, stdout="".join(lines), stderr="")


def lines_of(output: Iterable[OutputLine] | None) -> Iterator[OutputLine]:
    """Yield each line of a child's output pipe as it arrives; None is a child given no pipe."""
    yield from output or ()


def _emit_progress(line: str) -> None:
    """Write one line to stderr, flushed, as ``run_streaming``'s default sink.

    A write that fails takes the filesystem's free space with it into the
    failure.  The one failure that reaches this sink is a full filesystem, and
    the traceback on its own names whichever progress line happened to be
    writing when the space ran out, which is never the cause.
    """
    try:
        _ = sys.stderr.write(line)
        sys.stderr.flush()
    except OSError as exc:
        message = f"cannot write progress: {exc}; {_stderr_space_note()}"
        raise RuntimeError(message) from exc


def _stderr_space_note() -> str:
    """Name what stderr writes to and the bytes left on its filesystem.

    ``fileno`` is absent under a capturing harness and on a stream that is not
    a file, so what cannot be measured is reported as unmeasured rather than
    raised over the failure it is there to describe.
    """
    try:
        fd = sys.stderr.fileno()
        stats = os.fstatvfs(fd)
    except (AttributeError, OSError, ValueError) as exc:
        return f"free space behind stderr is unknown ({exc})"
    try:
        target = str(Path(f"/proc/self/fd/{fd}").readlink())
    except OSError:
        target = f"file descriptor {fd}"
    return f"{target} has {stats.f_bavail * stats.f_frsize} bytes free"


def git_ls_files(repo: Path, *patterns: str) -> list[RelPath]:
    """Return git-tracked paths (repo-relative POSIX strings) under ``repo``.

    Optional ``patterns`` are passed as ``git ls-files`` pathspecs. The result is
    the set a fresh checkout contains, so resolving against it (rather than
    ``Path.exists()``) never sees an untracked / gitignored working-tree file.
    The paths are read NUL-separated, so one holding a space or a byte git would
    quote reads as itself.
    """
    listed = run_capture(
        [find_executable("git"), "ls-files", "-z", *patterns], cwd=repo, check=True
    )
    return [RelPath(path) for path in listed.stdout.split("\0") if path]


# The build program Shake runs: the main shake.cabal names, and every .hs
# under shake/, where its modules live.  A tool reading its rules reads every
# source, so a rule moving from one module to another moves nothing it checks.
SHAKEFILE = RelPath("Shakefile.hs")
SHAKE_MODULES = RelPath("shake")

# The build program's text: its sources in path order, one after another.
ShakeSource = NewType("ShakeSource", str)


def is_shake_source(rel: RelPath) -> bool:
    """Return True when tracked path ``rel`` is a source of the build program."""
    return rel == SHAKEFILE or (rel.startswith(f"{SHAKE_MODULES}/") and rel.endswith(".hs"))


def shake_sources(root: Path) -> list[Path]:
    """Return the build program's sources under ``root``: the main, then the modules by path."""
    return [root / SHAKEFILE, *sorted((root / SHAKE_MODULES).rglob("*.hs"))]


def read_shake_program(root: Path) -> ShakeSource:
    """Return the text of the build program under ``root``.

    Raises:
        OSError: A source, the main included, could not be read or is not UTF-8.

    """
    texts: list[ShakeSource] = []
    for path in shake_sources(root):
        try:
            texts.append(ShakeSource(path.read_text(encoding="utf-8")))
        except UnicodeDecodeError as exc:
            raise OSError(errno.EILSEQ, f"not UTF-8 at byte {exc.start}", str(path)) from exc
    return ShakeSource("\n".join(texts))


# Git's own variables, which a hook exports and which point a git command at
# the hook's repository whatever directory it runs in: under GIT_DIR git takes
# the directory it runs in as that repository's work tree, under GIT_WORK_TREE
# it reads another directory as the work tree, and under GIT_INDEX_FILE a
# scratch copy's `apply --index` would stage its patch in the hook's index.
_GIT_HOOK_VARS = frozenset({"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"})


def git_clean_env() -> dict[str, str]:
    """Return this process's environment less the git variables a hook exports."""
    return {k: v for k, v in os.environ.items() if k not in _GIT_HOOK_VARS}


def git_toplevel(start: Path | None = None) -> Path:
    """Return the git work-tree root containing ``start`` (default: this file).

    The root is discovered from ``start``'s path alone, git running under
    ``git_clean_env``: a hook's exported ``GIT_DIR`` would otherwise make git
    take the directory it runs in as the work tree.

    Raises ``RuntimeError`` if ``start`` is not inside a git work tree.
    """
    anchor = start if start is not None else Path(__file__).resolve().parent
    result = run_capture(
        [find_executable("git"), "-C", str(anchor), "rev-parse", "--show-toplevel"],
        env=git_clean_env(),
    )
    if result.returncode != 0:
        message = f"not inside a git work tree: {anchor}"
        raise RuntimeError(message)
    return Path(result.stdout.strip())


def short_sha(repo_root: Path | None = None) -> str:
    """Return the short HEAD commit hash of the repository at ``repo_root``."""
    anchor = repo_root if repo_root is not None else git_toplevel()
    result = run_capture(
        [find_executable("git"), "-C", str(anchor), "rev-parse", "--short", "HEAD"],
        check=True,
    )
    return result.stdout.strip()


def _git_in(repo: Path, *args: str, stdin: bytes | None = None) -> bytes:
    """Run ``git -C repo <args>`` under ``git_clean_env``; return its stdout."""
    result = subprocess.run(
        [find_executable("git"), "-C", str(repo), *args],
        input=stdin,
        capture_output=True,
        env=git_clean_env(),
        check=False,
    )
    if result.returncode != 0:
        stderr = result.stderr.decode(errors="replace").strip()
        message = f"git {' '.join(args)} failed in {repo}: {stderr}"
        raise RuntimeError(message)
    return result.stdout


@contextlib.contextmanager
def scratch_worktree(repo_root: Path) -> Generator[Path]:
    """Yield a scratch copy of the work tree at ``repo_root``, removed on exit.

    The copy is a detached worktree of ``HEAD`` with the uncommitted diff to
    the tracked files applied, so it reads as the tree stands; an untracked
    file is not carried.  A tool that edits the sources it examines runs
    there, so a hook, a probe run or a commit reading the tree meanwhile never
    sees the edit.  The copy lives under the system's temporary directory; a
    process killed outright leaves it there and registered, where
    ``git worktree list`` shows it and ``git worktree remove --force`` clears
    it.  Raises ``RuntimeError`` naming the git step that failed.
    """
    work = Path(tempfile.mkdtemp(prefix="aletheia-scratch-"))
    tree = work / "tree"
    try:
        _ = _git_in(repo_root, "worktree", "add", "-q", "--detach", str(tree), "HEAD")
        diff = _git_in(
            repo_root,
            "diff",
            "--no-ext-diff",
            "--no-color",
            "--binary",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            "HEAD",
        )
        _ = _git_in(tree, "apply", "--index", "--allow-empty", stdin=diff)
        yield tree
    finally:
        with contextlib.suppress(RuntimeError):
            _ = _git_in(repo_root, "worktree", "remove", "--force", str(tree))
        shutil.rmtree(work, ignore_errors=True)


def prepare_artifact_dir(base: Path, sha: str) -> Path:
    """Return a fresh ``base / sha`` directory, removing any prior contents."""
    artifact_dir = base / sha
    if artifact_dir.exists():
        shutil.rmtree(artifact_dir)
    artifact_dir.mkdir(parents=True)
    return artifact_dir


def write_and_report_summary(artifact_dir: Path, summary: Mapping[str, object]) -> int:
    """Write ``summary.json`` under ``artifact_dir``, echo it, return the exit code.

    The exit code is 0 when ``summary["passed"]`` is truthy, else 1 -- the gate
    convention shared by the mutation and stability runners.
    """
    rendered = json.dumps(summary, indent=2)
    _ = (artifact_dir / "summary.json").write_text(rendered + "\n")
    emit(rendered)
    return 0 if summary["passed"] else 1


# --- crash-safe in-flight source restore ------------------------------------
# Shared by the tools that write a tracked source and must restore it even on
# an interrupt (the staleness gate's edit-and-revert checks, and IWYU's
# `--apply`, which restores a rewrite that does not type-check): track the
# original before each write, untrack after restoring, and install handlers so
# SIGINT/SIGTERM/atexit restore anything still in flight.

_inflight: dict[str, str] = {}  # path -> original content
_restore_handlers_installed: list[bool] = []  # sentinel (mutated, not rebound)


def track_inflight(path: str, original: str) -> None:
    """Record `path`'s `original` content so an interrupt can restore it."""
    _inflight[path] = original


def untrack_inflight(path: str) -> None:
    """Drop `path` from the restore set (its rewrite has already been undone)."""
    _ = _inflight.pop(path, None)


def restore_inflight() -> None:
    """Restore every file left rewritten by an interrupted operation."""
    for path_str, original in list(_inflight.items()):
        with contextlib.suppress(OSError):
            _ = Path(path_str).write_text(original, encoding="utf-8")
    _inflight.clear()


def _signal_restore(signum: int, _frame: object) -> None:
    """SIGINT/SIGTERM handler: restore rewritten files, then exit."""
    restore_inflight()
    sys.exit(128 + signum)


def install_restore_handlers() -> None:
    """Install atexit + SIGINT/SIGTERM restore handlers once (idempotent)."""
    if _restore_handlers_installed:
        return
    _ = atexit.register(restore_inflight)
    for sig in (signal.SIGINT, signal.SIGTERM):
        _ = signal.signal(sig, _signal_restore)
    _restore_handlers_installed.append(True)


# --- repo-wide single-Agda lock ---------------------------------------------
# Every Agda-invoking tool acquires this one exclusive lock before it touches
# Agda over the source tree: the check-properties driver, the warm IWYU
# process (whose `--apply` rewrites sources) and the staleness gate (which
# edits and reverts them).  It enforces the project's standing "one agda at a
# time, under its heap cap" rule and closes the read-during-write race: a
# second Agda operation must not read a file another holds rewritten and draw
# a verdict from it.
#
# Crash-safe BY CONSTRUCTION: the lock is an `flock` on an open fd, which the
# kernel releases when the holder exits for ANY reason -- including SIGKILL or a
# host crash -- so a crashed holder never leaves the tree locked.  The PID
# written into the file is purely diagnostic (it names the live holder in the
# contention message).  Release rides the context manager's `finally` (normal
# exit, or the SIGINT/SIGTERM `sys.exit` from `install_restore_handlers`).

_AGDA_LOCK_NAME = ".agda-tree.lock"


def _agda_lock_path() -> Path:
    """Return the repo-root sentinel path for the single-Agda lock."""
    return git_toplevel() / _AGDA_LOCK_NAME


def process_alive(pid: int) -> bool:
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


def _read_lock_pid(fd: int) -> int:
    """Read the PID recorded in the lock file (for the contention message)."""
    try:
        _ = os.lseek(fd, 0, os.SEEK_SET)
        text = os.read(fd, 32).decode(errors="replace").strip()
    except OSError:
        return -1
    try:
        return int(text)
    except ValueError:
        return -1


def _describe_lock_holder(pid: int) -> str:
    """Name the holder of a lock this process failed to take.

    A held flock has a live holder by construction, so a recorded pid that is
    not running is never a stale lock: the holder may be a process the recorded
    one handed its descriptor to, or a holder that has taken the lock and not
    yet written its pid.
    """
    if pid <= 0:
        return "held by a live process; no pid recorded"
    if process_alive(pid):
        return f"pid {pid}, alive"
    return f"held by a live process; the recorded pid {pid} is not running"


def _acquire_agda_lock(*, wait: bool) -> int | None:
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
    fd = os.open(path, os.O_CREAT | os.O_RDWR, 0o644)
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
    the `finally` closes the fd, which frees the `flock`.  See the section
    comment for the crash-safety rationale.
    """
    fd = _acquire_agda_lock(wait=wait)
    try:
        yield
    finally:
        if fd is not None:
            with contextlib.suppress(OSError):
                os.close(fd)  # closing the fd releases the flock


# ---------------------------------------------------------------------------
# Tree-scanning gates
#
# The gates that read the tracked tree as prose share what counts as prose: a
# tracked file that is not one of these binary shapes, with Markdown code
# masked so a string quoted as an example is documentation rather than the
# project speaking. One definition, so a new gate cannot disagree with the
# others about what it reads.
# ---------------------------------------------------------------------------

BINARY_SUFFIXES: frozenset[str] = frozenset(
    {
        ".png",
        ".jpg",
        ".jpeg",
        ".gif",
        ".ico",
        ".pdf",
        ".agdai",
        ".so",
        ".o",
        ".woff",
        ".woff2",
        ".ttf",
        ".zip",
        ".gz",
        ".sig",
        ".key",
        ".pub",
        ".wasm",
        ".xlsx",
    }
)

MARKDOWN_SUFFIXES: frozenset[str] = frozenset({".md", ".markdown"})


def is_prose_file(rel: str, is_exempt: Callable[[str], bool]) -> bool:
    """Return True when a prose gate reads tracked file ``rel``: not exempt, not a binary shape."""
    return not is_exempt(rel) and Path(rel).suffix not in BINARY_SUFFIXES


@dataclass(frozen=True)
class TreeScan:
    """What a walk over the tracked tree found, and what it could not read.

    ``unreadable`` holds one ``<path>: <reason>`` line per tracked file whose
    read raised, so a gate can name them; a scan with one is incomplete and
    vouches for nothing, whatever ``findings`` holds.
    """

    findings: list[str]
    unreadable: list[str]


def pattern_findings(
    rel: str, lines: Iterable[tuple[int, str]], patterns: Iterable[tuple[re.Pattern[str], str]]
) -> list[str]:
    """Return one ``<rel>:<lineno>: <why> -> <match>`` finding per pattern hit in ``lines``."""
    return [
        f"{rel}:{lineno}: {why} -> {match.group(0)!r}"
        for lineno, line in lines
        for pattern, why in patterns
        for match in pattern.finditer(line)
    ]


def scan_tracked_tree(
    repo: Path,
    is_exempt: Callable[[str], bool],
    scan_text: Callable[[str, str], list[str]],
) -> TreeScan:
    """Run ``scan_text`` over every tracked file of ``repo`` a prose gate reads.

    A file the read fails on (permissions, a path the index lists and the
    worktree lacks) is recorded rather than skipped. Decoding never raises:
    the read replaces undecodable bytes, and a path git can list holds no NUL.
    """
    findings: list[str] = []
    unreadable: list[str] = []
    for rel in git_ls_files(repo):
        if not is_prose_file(rel, is_exempt):
            continue
        try:
            text = (repo / rel).read_text(encoding="utf-8", errors="replace")
        except OSError as exc:
            unreadable.append(f"{rel}: {exc.strerror or exc}")
            continue
        findings.extend(scan_text(rel, text))
    return TreeScan(findings, unreadable)


def tree_scan_exit_code(scan: TreeScan) -> int:
    """Resolve a prose gate's exit status: 2 could-not-check, 1 findings, 0 clean.

    2 dominates 1: an unreadable file means the scan is incomplete, so the
    findings cannot be trusted as exhaustive, and the stronger signal wins.
    """
    if scan.unreadable:
        return 2
    return 1 if scan.findings else 0


def report_tree_scan(
    gate: str, scan: TreeScan, *, found: str, found_lines: list[str], clean: str
) -> int:
    """Print a prose gate's report for ``scan`` and return its exit status.

    Findings come first, under ``found`` and one ``found_lines`` entry per line,
    reported even when the scan is incomplete. Each unreadable file is then
    named on stderr and counted on stdout; ``clean`` is printed only when there
    was neither.
    """
    if scan.findings:
        emit(f"{gate}: {found}")
        for line in found_lines:
            emit(f"  {line}")
    for entry in scan.unreadable:
        _ = sys.stderr.write(f"{gate}: cannot read {entry}\n")
    if scan.unreadable:
        emit(f"{gate}: COULD NOT CHECK: {len(scan.unreadable)} tracked file(s) could not be read.")
    elif not scan.findings:
        emit(f"{gate}: {clean}")
    return tree_scan_exit_code(scan)


def gate_repo_root(gate: GateName) -> Path | None:
    """Return the repository's root, or None once ``gate`` said it runs outside one."""
    try:
        return git_toplevel()
    except RuntimeError:
        _ = sys.stderr.write(f"{gate}: not inside a git repo\n")
        return None


def workflow_files(gate: str, policy: str, repo_root: Path) -> list[Path] | None:
    """Return the workflow files under ``repo_root``, or None once the gate said there are none.

    A gate certifying ``policy`` over the workflows certifies nothing with no
    workflows to read, so a missing directory is the caller's could-not-check.
    """
    directory = repo_root / ".github" / "workflows"
    if not directory.is_dir():
        _ = sys.stderr.write(
            f"{gate}: FAIL — {directory} does not exist.\n"
            + f"This gate certifies {policy}; with no workflows to read it cannot certify\n"
            + "anything, and passing here would report a policy that was never applied.\n"
            + "Restore the directory, or drop this gate deliberately.\n",
        )
        return None
    return sorted(directory.glob("*.y*ml"))
