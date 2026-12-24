# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""CAN log file reader.

Read industry-standard CAN log files and convert frames for Aletheia analysis.
Supports ASC, BLF, CSV, DB, candump .log, MF4, and TRC formats via python-can.

Example:
```python
from aletheia import load_can_log, iter_can_log

# Eager: load entire file, one stream per log
client.start_stream()
frames = load_can_log("drive.blf")
responses = client.send_frames(frames)
client.end_stream()

# Lazy: iterate one frame at a time
client.start_stream()
for ts, can_id, dlc, data, ext, brs, esi in iter_can_log("highway.asc"):
    response = client.send_frame(ts, can_id, dlc, data, extended=ext, brs=brs, esi=esi)
client.end_stream()
```

"""

import gzip
import io
import logging
import math
import os
import struct
import threading
import zlib
from enum import StrEnum
from pathlib import Path
from typing import TYPE_CHECKING, Literal, NewType, override

from aletheia.client._types import CANFrameTuple, ValidationError, bytes_to_dlc
from aletheia.types import DLCByteCount, DLCCode

if TYPE_CHECKING:
    from collections.abc import Iterator

# python-can is an optional extra (`pip install aletheia[can]`).  Surface a
# clear, narrow ImportError naming the optional install rather than letting
# a bare `ModuleNotFoundError: No module named 'can'` bubble up.  Mirrors
# the narrow-swallow pattern in aletheia.__init__ for openpyxl / yaml.
_CAN_IMPORT_ERROR_MSG = (
    "aletheia.can_log requires python-can.  Install via 'pip install aletheia[can]'."
)

try:
    import can
    from can.io.blf import (
        FILE_HEADER_STRUCT,
        LOG_CONTAINER,
        OBJ_HEADER_BASE_STRUCT,
        BLFParseError,
    )
except ImportError as exc:
    # Preserve name="can" so aletheia.__init__'s `_missing_pkg(_, "can")` guard
    # recognises this as the optional-extra-absent case and tolerates it; a bare
    # ImportError(msg) would have name=None and make `import aletheia` hard-fail
    # whenever python-can is not installed (e.g. the base runtime image).
    raise ImportError(_CAN_IMPORT_ERROR_MSG, name="can") from exc

_SUPPORTED_EXTENSIONS: frozenset[str] = frozenset(
    {
        ".asc",
        ".blf",
        ".csv",
        ".db",
        ".log",
        ".mf4",
        ".trc",
    }
)


# A byte's place in a log, counted from 0 in the bytes the log library reads:
# decompressed, when the log is compressed.
_LogOffset = NewType("_LogOffset", int)

# Bytes of a log, as its file gives them.
_LogBytes = NewType("_LogBytes", bytes)

# A number that a header of a BLF log holds: a size, a version or a type.
_HeaderNumber = NewType("_HeaderNumber", int)


class _TextFormat(StrEnum):
    """The extension of a log written as lines of text, compressed or not."""

    ASC = ".asc"
    CSV = ".csv"
    LOG = ".log"
    TRC = ".trc"


def load_can_log(
    path: str | Path,
    *,
    skip_error_frames: bool = True,
    skip_remote_frames: bool = True,
    on_error: Literal["skip", "raise"] = "skip",
) -> list[CANFrameTuple]:
    """Load all CAN frames from a log file into memory.

    Args:
        path: Path to a CAN log file (.asc, .blf, .csv, .db, .log, .mf4, .trc)
        skip_error_frames: Skip CAN error frames (default True)
        skip_remote_frames: Skip remote transmission request frames (default True)
        on_error: a frame the log library reports it cannot read, whose time-stamp
            is no finite number, or whose byte count no CAN frame has: "skip" to leave
            it out, "raise" to raise there (ValidationError for the byte count,
            ValueError for the rest). "raise" also refuses, with a ValueError, a log
            cut short where its format shows the cut, compressed or not: a text log
            whose last line has no line end, or a BLF log whose size is not the one
            its header records. In both modes, a compressed log whose compressed bytes
            end before their end marker raises ValueError, and so does a BLF log the
            log library cannot read, or whose objects do not chain from its header to
            its end (in "skip" mode, only when its size is the one its header
            records). A BLF log is read in pieces, so a damaged size field asks for
            no more memory than the log holds

    Returns:
        List of ``CANFrameTuple`` (timestamp, can_id, dlc, data, extended,
        brs, esi) tuples

    """
    return list(
        iter_can_log(
            path,
            skip_error_frames=skip_error_frames,
            skip_remote_frames=skip_remote_frames,
            on_error=on_error,
        )
    )


def iter_can_log(
    path: str | Path,
    *,
    skip_error_frames: bool = True,
    skip_remote_frames: bool = True,
    on_error: Literal["skip", "raise"] = "skip",
) -> Iterator[CANFrameTuple]:
    """Lazily iterate CAN frames from a log file.

    Args:
        path: Path to a CAN log file (.asc, .blf, .csv, .db, .log, .mf4, .trc)
        skip_error_frames: Skip CAN error frames (default True)
        skip_remote_frames: Skip remote transmission request frames (default True)
        on_error: a frame the log library reports it cannot read, whose time-stamp
            is no finite number, or whose byte count no CAN frame has: "skip" to leave
            it out, "raise" to raise there (ValidationError for the byte count,
            ValueError for the rest). "raise" also refuses, with a ValueError, a log
            cut short where its format shows the cut, compressed or not: a text log
            whose last line has no line end, or a BLF log whose size is not the one
            its header records. In both modes, a compressed log whose compressed bytes
            end before their end marker raises ValueError, and so does a BLF log the
            log library cannot read, or whose objects do not chain from its header to
            its end (in "skip" mode, only when its size is the one its header
            records). A BLF log is read in pieces, so a damaged size field asks for
            no more memory than the log holds

    Yields:
        ``CANFrameTuple`` (timestamp, can_id, dlc, data, extended, brs, esi)
        tuples

    """
    resolved = Path(path)
    validate_path(resolved)
    try:
        yield from _frames(
            resolved,
            skip_error_frames=skip_error_frames,
            skip_remote_frames=skip_remote_frames,
            on_error=on_error,
        )
    except EOFError as exc:
        msg = f"the compressed log {resolved} ends before its end marker: the log may be cut short"
        raise ValueError(msg) from exc
    except (struct.error, zlib.error, BLFParseError) as exc:
        msg = f"the log library cannot read {resolved}: {str(exc) or type(exc).__name__}"
        raise ValueError(msg) from exc


def _frames(
    path: Path,
    *,
    skip_error_frames: bool,
    skip_remote_frames: bool,
    on_error: Literal["skip", "raise"],
) -> Iterator[CANFrameTuple]:
    """Yield the frames of the log at *path*, as :func:`iter_can_log` documents.

    A BLF log reaches the log library through :class:`_Pieces`, so a damaged
    size field asks for no more memory than the log holds.

    Raises:
        EOFError: the decompressor of a compressed log meets its end before its
            end marker.
        struct.error: the log library meets a damaged or cut BLF log.
        zlib.error: the log library cannot decompress a part of a BLF log.
        BLFParseError: the log library meets an object no BLF log holds.

    """
    _refuse_a_damaged_log(path, on_error)
    if effective_extension(path) == ".blf":
        with _blf_log(path) as log:
            yield from _converted(
                can.BLFReader(_Pieces(log)),
                skip_error_frames=skip_error_frames,
                skip_remote_frames=skip_remote_frames,
                on_error=on_error,
            )
    else:
        yield from _converted(
            can.LogReader(str(path)),
            skip_error_frames=skip_error_frames,
            skip_remote_frames=skip_remote_frames,
            on_error=on_error,
        )


def _converted(
    reader: can.LogReader | can.BLFReader,
    *,
    skip_error_frames: bool,
    skip_remote_frames: bool,
    on_error: Literal["skip", "raise"],
) -> Iterator[CANFrameTuple]:
    """Yield the frames of *reader*'s messages, as :func:`iter_can_log` documents, then stop it."""
    messages = _strictly(reader) if on_error == "raise" else reader
    try:
        for msg in messages:
            try:
                result = convert_message(
                    msg,
                    skip_error_frames=skip_error_frames,
                    skip_remote_frames=skip_remote_frames,
                )
            except ValueError, TypeError, ValidationError:
                if on_error == "raise":
                    raise
                continue

            if result is not None:
                yield result
    finally:
        reader.stop()


class _Complaints(logging.Handler):
    """The warnings the calling thread gives while this handler is on a logger."""

    def __init__(self) -> None:
        super().__init__(logging.WARNING)
        self._reading = threading.get_ident()
        self.records: list[logging.LogRecord] = []

    @override
    def emit(self, record: logging.LogRecord) -> None:
        if record.thread == self._reading:
            self.records.append(record)


def _strictly(reader: can.LogReader | can.BLFReader) -> Iterator[can.Message]:
    """Yield the reader's messages, and raise where it leaves out a frame it cannot read.

    The log library says so in a warning on the logger named after the reader's
    module, and nowhere else.  It is listened to only while it looks for the next
    message, so a log read between two of them answers for itself.

    Raises:
        ValueError: the library warned; the message holds its words.
        ValidationError: this program's logging turns those warnings off.

    """
    library = logging.getLogger(type(reader).__module__)
    if not library.isEnabledFor(logging.WARNING):
        msg = f'on_error="raise" needs the warnings of the logger {library.name}, which are off'
        raise ValidationError(msg)
    messages = iter(reader)
    while True:
        complaints = _Complaints()
        library.addHandler(complaints)
        try:
            message = next(messages, None)
        finally:
            library.removeHandler(complaints)
        if complaints.records:
            msg = f"a frame the log library cannot read: {complaints.records[0].getMessage()}"
            raise ValueError(msg)
        if message is None:
            return
        yield message


def _refuse_a_damaged_log(path: Path, on_error: Literal["skip", "raise"]) -> None:
    """Refuse a damaged log, where its format shows the damage: a text log or a BLF log.

    A text log is looked at in raise mode only; a BLF log in both modes
    (:func:`_refuse_a_damaged_blf`).

    Raises:
        ValueError: the log is cut short, its BLF objects break, or the log library
            cannot read a BLF header.

    """
    form = effective_extension(path)
    if form in _TextFormat and on_error == "raise":
        _refuse_a_cut_line(path)
    elif form == ".blf":
        _refuse_a_damaged_blf(path, on_error)


def _refuse_a_damaged_blf(path: Path, on_error: Literal["skip", "raise"]) -> None:
    """Refuse a BLF log whose size is not the size its header records, or whose objects break.

    The log library reads a cut BLF log without a word, or fails in the middle of
    a frame.  A writer records the size when it stops, so a longer log is one
    copied while it recorded, or one with bytes past its end.  The library also
    skips, without a word, an object that is not a container, and starts where a
    damaged header says: either can make a log give no frame.  A compressed log
    is measured and walked once decompressed, in one more read.

    Raise mode refuses all of it.  Skip mode refuses a break only in a log whose
    size is the one its header records: a cut log, or one copied while it
    recorded, breaks where it ends, and skip mode reads the frames before.  Skip
    mode leaves a header the library cannot read to the library, which raises
    reading it.

    Raises:
        ValueError: the log library cannot read the header, the sizes differ, or
            the objects break (:func:`_first_break`).

    """
    with _blf_log(path) as log:
        try:
            recorded = can.BLFReader(_Pieces(log)).file_size
        except (struct.error, BLFParseError) as exc:
            if on_error == "skip":
                return
            msg = f"the log library cannot read the header of {path}: {exc}"
            raise ValueError(msg) from exc
        _ = log.seek(0)
        # The header size, where the first object starts: the log library reads it
        # and keeps it nowhere.
        start: tuple[_LogOffset] = FILE_HEADER_STRUCT.unpack(log.read(FILE_HEADER_STRUCT.size))[1:2]
        broken = _first_break(log, *start)
        held = log.seek(0, os.SEEK_END)
    if on_error == "raise" and recorded > held:
        msg = (
            f"the header of {path} records {recorded} bytes, and the log holds {held}: "
            + "the log may be cut short"
        )
        raise ValueError(msg)
    if on_error == "raise" and recorded < held:
        msg = (
            f"the header of {path} records {recorded} bytes, and the log holds {held}: "
            + "the recording may be unfinished, or bytes may follow its end"
        )
        raise ValueError(msg)
    if broken is not None and recorded == held:
        msg = f"the objects of {path} break at byte {broken}: the log may be damaged"
        raise ValueError(msg)


def _first_break(log: io.BufferedIOBase, start: _LogOffset) -> _LogOffset | None:
    """Where the chain of a BLF log's objects breaks, or None when the chain is whole.

    The chain is whole when its first object starts at *start*, the header size
    the header records, each next one starts where the one before it ends, after
    its padding, and the last one ends where the log ends.  Each object must be
    a container, the only object the log library reads frames from.  The break
    is the start of the first object the log does not hold whole: one with
    another signature or type, a size shorter than an object's header, or an end
    past the log's end.  A header size past the log's end is a break there.

    The walk reads each object's header and seeks past its body, so a compressed
    log is decompressed once, as the walk goes.
    """
    previous: _LogOffset | None = None
    at = start
    while True:
        _ = log.seek(at)
        head = log.read(OBJ_HEADER_BASE_STRUCT.size)
        if len(head) < OBJ_HEADER_BASE_STRUCT.size:
            break
        fields: tuple[_LogBytes, _HeaderNumber, _HeaderNumber, _HeaderNumber, _HeaderNumber] = (
            OBJ_HEADER_BASE_STRUCT.unpack(head)
        )
        signature, _, _, size, kind = fields
        if signature != b"LOBJ" or kind != LOG_CONTAINER or size < OBJ_HEADER_BASE_STRUCT.size:
            return at
        previous, at = at, _LogOffset(at + size + size % 4)
    end = log.seek(0, os.SEEK_END)
    if at > end and previous is not None:
        return previous
    return None if at == end else at


def _blf_log(path: Path) -> io.BufferedIOBase:
    """Open the BLF log at *path* as bytes, through its decompressor when it is compressed."""
    return gzip.open(path) if _compressed(path) else path.open("rb")


class _Pieces(io.BufferedIOBase):
    """A BLF log as the log library reads it: in pieces, holding no more than the log gives.

    The log library asks for as many bytes as a size field of a BLF log names,
    up to 4 GiB, and a file asked so takes that much memory before it reads.  A
    damaged field then fails on a host with less memory.  This file reads in
    pieces and stops where the log ends.  It leaves the log open: the caller
    that opened the log closes it.
    """

    def __init__(self, log: io.BufferedIOBase) -> None:
        super().__init__()
        self._log = log

    @override
    def read(self, size: int | None = -1, /) -> _LogBytes:
        if size is None or size < 0:
            return _LogBytes(self._log.read())
        held = bytearray()
        while len(held) < size and (
            piece := self._log.read(min(size - len(held), io.DEFAULT_BUFFER_SIZE))
        ):
            held += piece
        return _LogBytes(bytes(held))


def _refuse_a_cut_line(path: Path) -> None:
    """Refuse a text log whose last line has no line end, as a recording cut short leaves it.

    The log library reads such a line without a word: it gives a frame whose bytes are
    wrong, or fewer, or no frame at all.

    Raises:
        ValueError: the log is not empty and its last byte is no line end.

    """
    if _ends_without_a_line_end(path):
        msg = (
            f"the last line of {path} has no line end: the log may be cut short. "
            + "If the log is whole, end its last line with a line end."
        )
        raise ValueError(msg)


def _ends_without_a_line_end(path: Path) -> bool:
    """Whether the log's content is not empty and its last byte is no line end.

    A plain log is read at its end.  A compressed log is decompressed once, in
    pieces, since its decompressor cannot start at the end.
    """
    if not _compressed(path):
        with path.open("rb") as log:
            if log.seek(0, os.SEEK_END) == 0:
                return False
            _ = log.seek(-1, os.SEEK_END)
            return log.read() != b"\n"
    last = b"\n"
    with gzip.open(path) as log:
        while piece := log.read(io.DEFAULT_BUFFER_SIZE):
            last = piece[-1:]
    return last != b"\n"


def validate_path(path: Path) -> None:
    """Validate that the file exists and has a supported extension."""
    if not path.exists():
        msg = f"CAN log file not found: {path}"
        raise FileNotFoundError(msg)

    ext = effective_extension(path)
    if ext not in _SUPPORTED_EXTENSIONS:
        raise ValidationError(
            f"Unsupported CAN log format '{ext}'. "
            + f"Supported: {', '.join(sorted(_SUPPORTED_EXTENSIONS))}"
        )


def effective_extension(path: Path) -> str:
    """Return the extension that names the log's format, in lower case, after a last ``.gz``.

    The log library reads a log's name so: ``data.ASC.gz`` is an ASC log, compressed.
    """
    suffixes = path.suffixes
    if len(suffixes) > 1 and _compressed(path):
        return suffixes[-2].lower()
    return path.suffix.lower()


def _compressed(path: Path) -> bool:
    """Whether the log library reads the log through its decompressor.

    It does when the last suffix is ``.gz``, in any case.
    """
    return path.suffix.lower() == ".gz"


def convert_message(
    msg: can.Message,
    *,
    skip_error_frames: bool,
    skip_remote_frames: bool,
) -> CANFrameTuple | None:
    """Convert a python-can Message to an Aletheia frame tuple.

    Returns None if the message should be skipped.
    """
    if skip_error_frames and msg.is_error_frame:
        return None
    if skip_remote_frames and msg.is_remote_frame:
        return None

    timestamp_us = timestamp_to_us(msg.timestamp)
    # ``msg.dlc`` from python-can is the byte count (cantools convention);
    # ``bytes_to_dlc`` converts to the 4-bit DLC code that ``CANFrameTuple``
    # carries (CAN wire convention).
    dlc: DLCCode = bytes_to_dlc(DLCByteCount(msg.dlc))
    data = normalize_data(msg.data, msg.dlc)
    # python-can carries CAN-FD BRS / ESI as ``bitrate_switch`` /
    # ``error_state_indicator`` on every ``Message``; both default to
    # ``False`` for CAN 2.0B logs.  Surface them only when the frame is
    # actually CAN-FD (``is_fd``), per ISO 11898-1:2015 — the bits do not
    # exist on a CAN 2.0B frame and ``None`` is the correct lift.
    brs: bool | None = msg.bitrate_switch if msg.is_fd else None
    esi: bool | None = msg.error_state_indicator if msg.is_fd else None

    return CANFrameTuple(
        timestamp_us,
        msg.arbitration_id,
        dlc,
        data,
        msg.is_extended_id,
        brs,
        esi,
    )


def timestamp_to_us(timestamp: float) -> int:
    """Convert seconds (float) to microseconds (int).

    Raises:
        ValueError: If *timestamp* is non-finite (NaN or ±infinity).  Both
            classes share one error so ``iter_can_log``'s ``on_error``
            contract stays total — "skip" drops the frame, "raise"
            propagates.  A bare ``int(±inf)`` would raise ``OverflowError``
            instead, which neither mode handles.

    """
    if not math.isfinite(timestamp):
        msg = f"non-finite CAN log timestamp: {timestamp}"
        raise ValueError(msg)
    return int(timestamp * 1_000_000)


def normalize_data(data: bytearray | None, dlc: int) -> bytearray:
    """Normalize CAN frame data to match the DLC byte count.

    - If data is None (remote frames), return dlc zero bytes
    - If data length matches dlc, return a copy
    - Otherwise, pad with zeros or truncate to dlc bytes
    """
    if data is None:
        return bytearray(dlc)
    return data[:dlc].ljust(dlc, b"\x00")


__all__ = ["iter_can_log", "load_can_log"]
