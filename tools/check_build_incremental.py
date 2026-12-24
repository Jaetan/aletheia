# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Staleness + incrementality gate — the build rebuilds what changed, only that, never stale.

The build's honest dependency graph (the Shakefile ``.so`` rule depends on the
``.agda`` sources; ``aletheia.cabal`` lists every MAlonzo module so cabal tracks
the real ``.hs -> .so`` graph) must rebuild ``libaletheia-ffi.so`` when, and
only when, a source or a compiler the shim's project names changes.  This gate is
the behavioral regression test that the graph stays correct.  It checks these
properties:

1. **Never stale** — editing a runtime string literal in a source must REACH the
   ``.so``, and reverting it must too.  This is the failure the old ``rm -rf``
   sledgehammer masked by always full-rebuilding.  Probed at TWO structurally
   distant modules (Protocol/ResponseFormat and DBC/Validator/Checks) so a graph bug that
   breaks propagation for only one subtree is caught: both edits land in one build,
   and BOTH distinct tokens must appear in the ``.so``.  The C header is probed
   too, through the one value of it the library reports: an edit to
   ``ALETHEIA_ABI_VERSION`` must change what ``aletheia_abi_version()`` answers,
   which holds only if the build rebuilds what the header feeds.

2. **Incremental** — a no-op build (nothing changed) must NOT relink the ``.so``
   (its mtime stays put).  A regression back to the always-full-rebuild
   sledgehammer would pass property 1 (edits still reach the ``.so``) but fail
   here.  Asserted structurally (was the artifact rewritten?), never by wall-clock.
3. **A compiler move rebuilds** — the GHC and the C compiler the shim's project
   names are no files in the tree, so each moving must still reach what it
   compiles: with a stand-in first on the search path that reports another
   ``--version`` and passes every other call to the real compiler, a build
   must run the library's rule again.  The C compiler's stand-in also marks each
   object it makes of the shim's C, and the marks must reach the ``.so``, and a
   stand-in kernel be rebuilt.  It moves twice at one path, as a package upgrade
   moves it: a new path alone makes cabal build again, another program at a path
   it knows does not.  A build on the real compiler follows each compiler's
   moves, so a passing gate ends on it.
4. **A stale sibling build is never copied** — cabal keeps a build per
   compiler and per optimization level beside the current one, so the edits of
   property 1 are built with a sibling present (another optimization level's
   library, cabal's ``opt/`` tree, a decoy when none is there): copying it
   would leave the edits out of the ``.so``, and refusing it as ambiguous
   fails the build.
5. **The same sources build the same library** — back on the sources and the
   compilers it started from, the run ends on the baseline ``.so`` byte for
   byte.  The foreign library compiles to deterministic objects
   (``-fobject-determinism``), and ``tools/check_install_freshness.py`` compares
   a deployed copy with the ``.so`` by build-id, so a rebuild of the same
   sources must not move it.

The first four oracles are *behavioral* (does the edit reach the artifact? was it
relinked?); the fifth compares bytes, the library the run ends on against the one
it started from, never against a from-scratch build.

Crash behaviour: every edited source is restored on exit, on SIGINT and on
SIGTERM.  SIGKILL bypasses that and leaves the run's marker in the two sources.
The build runs under ``run_guarded``, so it stops when the run dies, SIGKILL
included, rather than relinking the ``.so`` with the marker in it, and its
output reaches the gate's own as it comes.  The marker
names the run that wrote it, by pid and start time, and the startup check
refuses on one, saying which run left it, whether that run still lives, and the
edit that restores the file.  The check also refuses while a build still holds
Shake's lock, naming the process, since a build nothing stopped looks like that
from outside.  Two runs
cannot overlap: the gate holds the repo-wide Agda lock for its whole body, and a
second run reports the lock as held.  A marker left in the ``.so`` clears on the
next build over restored sources, and this gate refuses to run against one.
Run this isolated from any other ``.so`` consumer (it transiently mutates the
shared artifact).

Run: ``python -m tools.check_build_incremental``  (exit 0 = pass, 1 = fail).
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import os
import re
import shlex
import struct
import subprocess
import sys
import tempfile
from datetime import UTC, datetime
from functools import partial
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType

from tools._agda_lock import ProcessId, agda_tree_lock, process_alive
from tools._common import (
    emit,
    find_executable,
    install_restore_handlers,
    run_guarded,
    shim_c_compiler,
    shim_ghc,
    track_inflight,
    untrack_inflight,
)
from tools._progress import reported, reporting
from tools._warm import REPO_ROOT

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Callable

    from tools._common import CommandWord

_SO = REPO_ROOT / "build" / "libaletheia-ffi.so"
# A stand-in kernel the shim's C compiler builds, read after a move of that compiler.
_STAND_IN = REPO_ROOT / "build" / "stand-ins" / "null_kernel.so"
_HEADER = REPO_ROOT / "haskell-shim" / "include" / "aletheia.h"
_SHAKE_LOCK = REPO_ROOT / "build" / ".shake.lock"

# A marker is the token this gate splices into a runtime string literal.  It
# names the run that wrote it, so a leftover can say which run was killed and
# whether that run still lives; the unnamed form is what an older gate wrote.
MARKER_PREFIX = "ALETHEIA_STALE_PROBE_"
_MARKER = re.compile(rb"ALETHEIA_STALE_PROBE_([A-Z]+)(?:_pid(\d+)_(\d{8}T\d{6}Z))?")
_RUN_ID = f"pid{os.getpid()}_{datetime.now(UTC):%Y%m%dT%H%M%SZ}"

# Linux x86_64 ``struct flock``: l_type, l_whence, l_start, l_len, l_pid.
_FLOCK = "hhqqi"

# The SHA-256 of a library's bytes, as hex.
LibraryDigest = NewType("LibraryDigest", str)

# The release a moved compiler's stand-in reports: the run's marker, so a library
# a killed run left names that run, as it does for the source probes.
MovedRelease = NewType("MovedRelease", str)
_FIRST_RELEASE = MovedRelease(f"{MARKER_PREFIX}MOVED_{_RUN_ID}")
_SECOND_RELEASE = MovedRelease(f"{MARKER_PREFIX}MOVEDAGAIN_{_RUN_ID}")
# Lines of a stand-in's script that run before it passes the call on.
ScriptLines = NewType("ScriptLines", str)
# What a moved C compiler's stand-in leaves in an object, as the library carries it.
ObjectMark = NewType("ObjectMark", bytes)
# The library's C sources, spelled as the shim's cabal file and so GHC spell them.
_C_SOURCES = tuple(
    source.relative_to(REPO_ROOT / "haskell-shim")
    for source in sorted((REPO_ROOT / "haskell-shim" / "cbits").glob("*.c"))
)


class RunMarker(NamedTuple):
    """One marker found in a source or in the ``.so``, and the run it names."""

    text: str  # the whole token as found
    tag: str  # which probe wrote it
    pid: ProcessId | None  # the writing process, or None for the unnamed form
    started: str | None  # the run's UTC start, or None for the unnamed form


def markers_in(data: str | bytes) -> list[RunMarker]:
    """Every marker in ``data``, in order of appearance."""
    raw = data.encode() if isinstance(data, str) else data
    found: list[RunMarker] = []
    for match in _MARKER.finditer(raw):
        pid = match.group(2)
        started = match.group(3)
        found.append(
            RunMarker(
                text=match.group(0).decode(),
                tag=match.group(1).decode(),
                pid=ProcessId(int(pid)) if pid else None,
                started=started.decode() if started else None,
            )
        )
    return found


def describe_run(marker: RunMarker) -> str:
    """Say which run wrote ``marker`` and whether it still lives."""
    if marker.pid is None:
        return "an unnamed run, from a gate older than this one"
    state = "still alive" if process_alive(marker.pid) else "gone"
    return f"pid {marker.pid}, started {marker.started}, {state}"


def shake_lock_holder(lock: Path) -> int | None:
    """Return the pid holding Shake's lock on ``lock``, or None when nobody does.

    Shake takes a POSIX record lock on the file for the whole build, and the
    kernel releases it when the holder exits however it exits, so the file's
    existence says nothing and only F_GETLK does.  A lock this process holds
    reads as free, which is fine: the gate asks before it builds.
    """
    if not lock.exists():
        return None
    fd = os.open(lock, os.O_RDONLY)
    try:
        query = struct.pack(_FLOCK, fcntl.F_WRLCK, os.SEEK_SET, 0, 0, 0)
        answer = fcntl.fcntl(fd, fcntl.F_GETLK, query)
    finally:
        os.close(fd)
    kind, _, _, _, pid = struct.unpack(_FLOCK, answer[: struct.calcsize(_FLOCK)])
    return None if kind == fcntl.F_UNLCK else int(pid)


class Probe(NamedTuple):
    """One runtime-string edit site, in a distinct module, that must reach the .so."""

    file: Path
    anchor: str  # the literal as it appears in source, e.g. '"uncached_atom"'
    sentinel: str  # the anchor with the token spliced in before the closing quote
    token: bytes  # distinctive bytes present in the .so iff the edit propagated


def _probe(rel: str, anchor_inner: str, tag: str) -> Probe:
    """Build a probe from a repo-relative file, the inner literal text, and a unique tag."""
    token = f"{MARKER_PREFIX}{tag}_{_RUN_ID}"
    return Probe(
        file=REPO_ROOT / rel,
        anchor=f'"{anchor_inner}"',
        sentinel=f'"{anchor_inner}_{token}"',
        token=token.encode(),
    )


# Two probes in structurally distant runtime modules: the `unknown_comment_target`
# issue code (Protocol/ResponseFormat) and a validator warning's text
# (DBC/Validator/Checks).  Each is a runtime string literal compiled verbatim into
# the .so (response formatting and validation are live) and read by no proof, so
# an edit to it builds: a key or a tag the DBC formatter writes is held by the
# JSON round trip and the reply proof, where an edit fails the build instead of
# showing propagation.  A distinct token per probe means BOTH must propagate, so
# a graph bug in one subtree can't hide behind the other.  If an anchor is
# renamed the gate fails LOUDLY (startup check); repoint it at a current runtime
# literal the .so actually contains and no proof reads.  Note a spec-only module
# (e.g. LTL/JSON/Format) is NOT in the runtime closure even if its string also
# appears in the .so via a sibling: its edit won't propagate.
_PROBES: tuple[Probe, ...] = (
    _probe("src/Aletheia/Protocol/ResponseFormat.agda", "unknown_comment_target", "RF"),
    _probe("src/Aletheia/DBC/Validator/Checks.agda", "mux value matching may be unreliable", "DBC"),
)


# The header arm.  The ABI version is the one value of the header the library
# reports: cbits/abi_version.c returns it, and a build that did not rebuild what
# the header feeds answers the old number.  The edit carries the run's marker in
# a comment, so the leftovers check catches a run killed before it restored the
# header, as it does for the source probes.
AbiVersion = NewType("AbiVersion", int)
HeaderText = NewType("HeaderText", str)
_VERSION_LINE = re.compile(r"constexpr uint32_t ALETHEIA_ABI_VERSION = (\d+);")
# Far from any version the header will reach, so a reading of it is the probe's.
_VERSION_OFFSET = 100_000
_HEADER_TOKEN = f"{MARKER_PREFIX}HDR_{_RUN_ID}"


def _header_version(text: HeaderText) -> AbiVersion | None:
    """Return the ABI version the header text defines, or None when it defines none."""
    match = _VERSION_LINE.search(text)
    return AbiVersion(int(match[1])) if match else None


def _edited_header(text: HeaderText, version: AbiVersion) -> HeaderText:
    """Return the header with its ABI version moved by the offset, the run's marker beside it."""
    probe = version + _VERSION_OFFSET
    return HeaderText(
        _VERSION_LINE.sub(
            f"constexpr uint32_t ALETHEIA_ABI_VERSION = {probe}; /* {_HEADER_TOKEN} */",
            text,
            count=1,
        )
    )


def _library_version() -> AbiVersion | None:
    """Return the ABI version the built library answers, read in a process of its own."""
    result = subprocess.run(
        [
            sys.executable,
            "-c",
            "import ctypes, sys; print(ctypes.CDLL(sys.argv[1]).aletheia_abi_version())",
            str(_SO),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    answer = result.stdout.strip()
    return AbiVersion(int(answer)) if result.returncode == 0 and answer.isdigit() else None


def _build(path_first: Path | None = None) -> None:
    """Run ``cabal run shake -- build`` under ``run_guarded``; raise on failure.

    The build's merged output goes to this gate's standard output as the build
    writes it, so a step running the gate reports the build's own progress.
    ``path_first`` is a folder put first on the build's search path, where a
    moved compiler's stand-in sits.
    """
    words = [find_executable("cabal"), "run", "shake", "--", "build"]
    if path_first is not None:
        search = f"PATH={path_first}{os.pathsep}{os.environ.get('PATH', '')}"
        words = [find_executable("env"), search, *words]
    sys.stdout.flush()  # what the gate printed comes before the build's own lines
    result = run_guarded(words, cwd=REPO_ROOT, output=sys.stdout)
    if result.returncode != 0:
        message = f"`cabal run shake -- build` failed (exit {result.returncode})"
        raise RuntimeError(message)


def _fail(msg: str) -> None:
    """Emit a gate-failure line under the standard prefix."""
    emit(f"build-incremental gate: FAIL — {msg}")


def _rel(path: Path) -> str:
    """Spell ``path`` relative to the repository root, for messages."""
    return str(path.relative_to(REPO_ROOT)) if path.is_relative_to(REPO_ROOT) else str(path)


def _check_no_leftovers() -> bool:
    """Refuse on what a killed run leaves behind, before anything is built or captured.

    Runs before the baseline build on purpose: a build over a marked source
    relinks the marker into the ``.so``, and capturing the marked text as the
    original would write it back as the restore.
    """
    clean = True
    for marker in markers_in(_HEADER.read_text(encoding="utf-8")):
        clean = False
        _fail(
            f"{_rel(_HEADER)} carries the marker of an interrupted gate run "
            + f"({describe_run(marker)}): restore its ALETHEIA_ABI_VERSION line, "
            + "the version less the probe's offset and no comment after it"
        )
    for probe in _PROBES:
        for marker in markers_in(probe.file.read_text(encoding="utf-8")):
            clean = False
            _fail(
                f"{_rel(probe.file)} carries the marker of an interrupted gate run "
                + f"({describe_run(marker)}): the run was killed after editing the "
                + "file and before restoring it"
            )
            left = f'"{probe.anchor[1:-1]}_{marker.text}"'
            emit(f"  restore it by replacing {left} with {probe.anchor}")
    holder = shake_lock_holder(_SHAKE_LOCK)
    if holder is not None:
        clean = False
        _fail(
            f"a build (pid {holder}) holds {_rel(_SHAKE_LOCK)}; wait for it to finish. "
            + "This gate edits sources the build reads and rebuilds the .so, so it does not "
            + "run beside another build"
        )
    return clean


def _check_baseline() -> dict[Path, str] | None:
    """Establish a clean baseline; return each probe file's original text, or None on failure."""
    _build()  # a no-op ~0.1s when already built
    if not _SO.exists():
        _fail(f"{_SO} was not produced")
        return None
    for marker in markers_in(_SO.read_bytes()):
        _fail(
            f"the .so carries the marker {marker.text!r} of an earlier run ({describe_run(marker)})"
        )
        return None
    originals: dict[Path, str] = {}
    for probe in _PROBES:
        text = probe.file.read_text(encoding="utf-8")
        if probe.anchor not in text:
            _fail(f"anchor {probe.anchor} not found in {probe.file}")
            emit("  (the probe string moved; point it at a current runtime string literal)")
            return None
        originals[probe.file] = text
    header = HeaderText(_HEADER.read_text(encoding="utf-8"))
    version = _header_version(header)
    if version is None:
        _fail(f"{_rel(_HEADER)} defines no ALETHEIA_ABI_VERSION the gate can read")
        return None
    if _library_version() != version:
        _fail(f"the baseline .so does not answer the header's ABI version {version} (STALE)")
        return None
    originals[_HEADER] = header
    return originals


def _sibling_build() -> Path:
    """Return where cabal lays out the shim's library at another optimization level.

    ``cabal list-bin`` names the current build; its ``opt/`` sibling is the
    ``-O2`` one cabal keeps beside it.  Raises when the layout is not cabal's.
    """
    listed = run_guarded(
        [find_executable("cabal"), "list-bin", "aletheia-ffi"], cwd=REPO_ROOT / "haskell-shim"
    )
    built = listed.stdout.strip().splitlines()[-1] if listed.returncode == 0 else ""
    marker = "/f/aletheia-ffi/build/"
    if marker not in built:
        message = f"`cabal list-bin aletheia-ffi` names no library in cabal's layout: {built!r}"
        raise RuntimeError(message)
    return Path(built.replace(marker, "/f/aletheia-ffi/opt/build/"))


def _plant_sibling() -> list[Path]:
    """Put a stale sibling build where cabal would leave one; return what it made, deepest first."""
    sibling = _sibling_build()
    if sibling.exists():
        return []
    made = [directory for directory in sibling.parents if not directory.exists()]
    sibling.parent.mkdir(parents=True, exist_ok=True)
    _ = sibling.write_bytes(b"a stale sibling build the library rule must not copy\n")
    return [sibling, *made]


def _remove_planted(planted: list[Path]) -> None:
    """Remove what ``_plant_sibling`` made, the file and then each directory it created."""
    for made in planted:
        if made.is_dir():
            made.rmdir()
        else:
            made.unlink(missing_ok=True)


def _check_edits_and_reverts(originals: dict[Path, str]) -> bool:
    """Edit all anchors → build → all reach .so; revert all → build → none do.  True iff sound."""
    # 1. edit ALL → one build: every edit MUST reach the .so (else the build is stale).
    for probe in _PROBES:
        edited = originals[probe.file].replace(probe.anchor, probe.sentinel)
        _ = probe.file.write_text(edited, encoding="utf-8")
    header = HeaderText(originals[_HEADER])
    version = _header_version(header)
    if version is None:
        _fail(f"{_rel(_HEADER)} lost its ALETHEIA_ABI_VERSION after the baseline read it")
        return False
    _ = _HEADER.write_text(_edited_header(header, version), encoding="utf-8")
    _build()
    if _library_version() != version + _VERSION_OFFSET:
        _fail(f"an edit to {_HEADER.name} did not reach the .so (STALE)")
        return False
    emit(f"  edit to {_HEADER.name} reached the .so ✓")
    so_bytes = _SO.read_bytes()
    for probe in _PROBES:
        if probe.token not in so_bytes:
            _fail(f"an edit to {probe.file.name} did not reach the .so (STALE)")
            return False
        emit(f"  edit to {probe.file.name} reached the .so ✓")
    # 2. revert ALL → one build: every revert MUST reach the .so too.
    for probe in _PROBES:
        _ = probe.file.write_text(originals[probe.file], encoding="utf-8")
    _ = _HEADER.write_text(originals[_HEADER], encoding="utf-8")
    _build()
    if _library_version() != version:
        _fail(f"a revert of {_HEADER.name} did not reach the .so (STALE)")
        return False
    emit(f"  revert of {_HEADER.name} reached the .so ✓")
    so_bytes = _SO.read_bytes()
    for probe in _PROBES:
        if probe.token in so_bytes:
            _fail(f"a revert of {probe.file.name} did not reach the .so (STALE)")
            return False
        emit(f"  revert of {probe.file.name} reached the .so ✓")
    emit("  the edits and reverts were built beside a stale sibling build ✓")
    return True


def _check_incremental() -> bool:
    """Assert a no-op build does not relink the .so (mtime stable); True iff incremental."""
    mtime_before = _SO.stat().st_mtime_ns
    _build()
    if _SO.stat().st_mtime_ns != mtime_before:
        _fail("a no-op build relinked the .so (NOT incremental — sledgehammer?)")
        return False
    emit("  no-op build did not relink the .so ✓")
    return True


def _write_moved(
    compiler: CommandWord, folder: Path, release: MovedRelease, first: ScriptLines
) -> None:
    """Write into ``folder`` a stand-in for ``compiler`` whose ``--version`` names ``release``.

    Every other call runs the lines ``first`` and passes to the real compiler.
    """
    real = shlex.quote(find_executable(compiler))
    script = folder / compiler
    _ = script.write_text(
        "#!/usr/bin/env bash\n"
        + 'if [ "$#" -eq 1 ] && [ "$1" = "--version" ]; then\n'
        + f'  printf "%s ({release})\\n" "$({real} --version)"\n'
        + "  exit 0\n"
        + "fi\n"
        + first
        + f'exec {real} "$@"\n',
        encoding="utf-8",
    )
    script.chmod(0o755)


def _object_mark(release: MovedRelease, source: Path) -> ObjectMark:
    """Return the mark the object ``release`` made of ``source`` carries into the library."""
    return ObjectMark(f"{release} {source}".encode())


def _write_moved_c_compiler(compiler: CommandWord, folder: Path, release: MovedRelease) -> None:
    """Write a moved C compiler's stand-in, which marks each object it makes of the shim's C.

    GHC hands the C compiler its words in a response file, one quoted word a line.  In a call
    whose file names one of the shim's C sources the stand-in includes a header first, whose
    identification string names the release and the source, and the link carries it into the
    library.
    """
    header = folder / "mark.h"
    _ = header.write_text(
        f'__asm__(".ident \\"{release} " SOURCE_OF_THE_MARK "\\"");\n', encoding="utf-8"
    )
    real = shlex.quote(find_executable(compiler))
    lines = ScriptLines(
        'for word in "$@"; do\n'
        + '  [[ "$word" == @* ]] || continue\n'
        + '  source=$(grep \'^"cbits/\' "${word#@}") || continue\n'
        + f'  exec {real} "$@" "-DSOURCE_OF_THE_MARK=$source" -include {shlex.quote(str(header))}\n'
        + "done\n"
    )
    _write_moved(compiler, folder, release, lines)


def library_digest(path: Path) -> LibraryDigest:
    """Return the SHA-256 of the library at ``path``, as hex."""
    return LibraryDigest(hashlib.sha256(path.read_bytes()).hexdigest())


def _check_same_library(baseline: LibraryDigest) -> bool:
    """Assert the run ended on the baseline .so byte for byte; True iff it did."""
    if library_digest(_SO) != baseline:
        _fail(
            "the .so the run ended on is not the baseline's byte for byte: a rebuild of the "
            + "same sources changed it (NOT deterministic)"
        )
        return False
    emit("  the same sources built the baseline .so byte for byte ✓")
    return True


def _check_ghc_move() -> bool:
    """Move the GHC the shim's project names; True iff the library's rule runs again."""
    compiler = shim_ghc()
    with tempfile.TemporaryDirectory() as folder:
        _write_moved(compiler, Path(folder), _FIRST_RELEASE, ScriptLines(""))
        so_before = _SO.stat().st_mtime_ns
        _build(path_first=Path(folder))
        if _SO.stat().st_mtime_ns == so_before:
            _fail(f"a move of {compiler} did not rebuild the .so (STALE)")
            return False
    emit(f"  a move of {compiler} rebuilt the .so ✓")
    _build()  # back on the compiler the project names
    return True


def _check_c_compiler_moves() -> bool:
    """Move the C compiler twice at one path; True iff each move rebuilds what it compiles."""
    compiler = shim_c_compiler()
    with tempfile.TemporaryDirectory() as folder:
        for release in (_FIRST_RELEASE, _SECOND_RELEASE):
            _write_moved_c_compiler(compiler, Path(folder), release)
            stand_in_before = _STAND_IN.stat().st_mtime_ns
            _build(path_first=Path(folder))
            library = _SO.read_bytes()
            kept = [str(c) for c in _C_SOURCES if _object_mark(release, c) not in library]
            if kept:
                _fail(f"a move of {compiler} did not compile {', '.join(kept)} again (STALE)")
                return False
            if _STAND_IN.stat().st_mtime_ns == stand_in_before:
                _fail(f"a move of {compiler} did not rebuild {_rel(_STAND_IN)} (STALE)")
                return False
            emit(f"  a move of {compiler} rebuilt the .so's C and {_STAND_IN.name} ✓")
    _build()  # back on the compiler the project names
    return True


def _check_compiler_moves() -> bool:
    """Move each compiler the shim's project names; True iff each move rebuilds what it compiles."""
    return _check_ghc_move() and _check_c_compiler_moves()


def properties_hold(
    edits_and_reverts: Callable[[], bool], same_library: Callable[[], bool]
) -> bool:
    """Run the gate's property checks in order, each reported as it passes; stop at a failure."""
    checks = (edits_and_reverts, _check_incremental, _check_compiler_moves, same_library)
    return all(check() for check in reported(checks, Prose("checks")))


def _run() -> int:
    """Run the staleness + incrementality checks; restore every edited source always."""
    if not _check_no_leftovers():
        return 1
    originals = _check_baseline()
    if originals is None:
        return 1
    baseline = library_digest(_SO)

    install_restore_handlers()
    for path in (*(probe.file for probe in _PROBES), _HEADER):
        track_inflight(str(path), originals[path])
    planted = _plant_sibling()
    try:
        if not properties_hold(
            partial(_check_edits_and_reverts, originals), partial(_check_same_library, baseline)
        ):
            return 1
    finally:
        for path in (*(probe.file for probe in _PROBES), _HEADER):
            _ = path.write_text(originals[path], encoding="utf-8")
            untrack_inflight(str(path))
        _remove_planted(planted)

    emit(
        "=== build-incremental gate: PASS — edits/reverts reach the .so; no-op is incremental; "
        + "a compiler move rebuilds; a stale sibling build is never copied; the same sources "
        + "build the same .so ==="
    )
    return 0


def main() -> int:
    """Hold the repo-wide Agda lock, so two runs cannot overlap, and run the checks."""
    argparse.ArgumentParser(description=__doc__).parse_args()  # no options; --help only
    with agda_tree_lock():
        return _run()


if __name__ == "__main__":
    sys.exit(reporting(main, Prose("build staleness")))
