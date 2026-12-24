# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The CAN log reader on a log it cannot read whole.

Tests cover:
- Damaged lines: left out or raised, as ``on_error`` says
- A cut log: a text log without its last line end, or a BLF log not the size
  its header records, refused in raise mode; a cut compressed log, refused in both
- A damaged BLF log: one the log library cannot read, raised in both modes; one
  whose objects break, refused in raise mode, and in skip mode where its size is
  the one its header records
- A damaged size field of a BLF log, read under a cap on memory
- A compressed text log, its last line end checked in pieces of memory
- A log's extension read in any case
"""

import gzip
import logging
import os
import re
import subprocess
import sys
import tracemalloc
import zlib
from enum import IntEnum, StrEnum
from pathlib import Path
from typing import TYPE_CHECKING, Literal, LiteralString, NewType

import can
import pytest

import aletheia
from aletheia import ValidationError
from aletheia.can_log import (
    iter_can_log,
    load_can_log,
)
from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Iterator


class _DamagedLog(StrEnum):
    """A log of three frames whose second one is cut short, one per format that warns about it."""

    ASC_A_BYTE_MISSING = """\
date Sat Dec 20 10:00:00.000 2026
base hex  timestamps absolute
internal events logged
   1.000000 1  100             Rx   d 1 01
   1.500000 1  100             Rx   d 2 FF
   2.000000 1  100             Rx   d 1 02
"""
    ASC_NOT_A_BYTE = """\
date Sat Dec 20 10:00:00.000 2026
base hex  timestamps absolute
internal events logged
   1.000000 1  100             Rx   d 1 01
   1.500000 1  100             Rx   d 2 FF ZZ
   2.000000 1  100             Rx   d 1 02
"""
    TRC_A_BYTE_MISSING = """\
;$FILEVERSION=1.1
;$STARTTIME=0
     1)      1000.0  Rx         0100  1  01
     2)      1500.0  Rx         0100  2  FF
     3)      2000.0  Rx         0100  1  02
"""

    def write(self, folder: Path) -> Path:
        """Write the log under the extension its name starts with."""
        path = folder / f"damaged.{self.name.partition('_')[0].lower()}"
        path.write_text(self)
        return path


class _ReaderBesideAnother:
    """A reader of one frame, while another thread's read warns on the same logger."""

    def __init__(self, path: LiteralString) -> None:
        self.path = path

    def __iter__(self) -> Iterator[can.Message]:
        warning = {"levelno": logging.WARNING, "msg": "elsewhere", "thread": 0}
        logging.getLogger(__name__).handle(logging.makeLogRecord(warning))
        yield can.Message(timestamp=1.0, arbitration_id=0x100, data=bytearray([7]))

    def stop(self) -> None:
        """Nothing is open."""


class TestDamagedLines:
    """A frame the log library cannot read is left out, or raised, as ``on_error`` says."""

    @pytest.mark.parametrize("log", _DamagedLog)
    def test_skip_mode_keeps_the_frames_around_it(self, tmp_path: Path, log: _DamagedLog) -> None:
        """Skip mode leaves the damaged frame out."""
        frames = load_can_log(log.write(tmp_path), on_error="skip")
        assert [f.data for f in frames] == [bytearray([1]), bytearray([2])]

    @pytest.mark.parametrize("log", _DamagedLog)
    def test_raise_mode_stops_at_it(self, tmp_path: Path, log: _DamagedLog) -> None:
        """Raise mode gives the frame before it, then raises with the library's own words."""
        frames = iter_can_log(log.write(tmp_path), on_error="raise")
        assert next(frames).data == bytearray([1])
        with pytest.raises(ValueError, match=r"^a frame the log library cannot read: .*\bFF\b"):
            _ = next(frames)

    def test_raise_mode_sees_the_last_line(self, tmp_path: Path) -> None:
        """A log cut short in its last frame raises where the log ends."""
        path = tmp_path / "cut.asc"
        path.write_text(_DamagedLog.ASC_A_BYTE_MISSING.rsplit("\n", 2)[0] + "\n")
        frames = iter_can_log(path, on_error="raise")
        assert next(frames).data == bytearray([1])
        with pytest.raises(ValueError, match="only found 1"):
            _ = next(frames)

    def test_a_log_read_between_two_frames_of_another_keeps_its_warning(
        self, tmp_path: Path, caplog: pytest.LogCaptureFixture
    ) -> None:
        """A strict read answers for its own log only, and leaves the library's logger as it was."""
        sound = tmp_path / "sound.asc"
        sound.write_text(_DamagedLog.ASC_A_BYTE_MISSING.replace("d 2 FF", "d 1 FF"))
        strict = iter_can_log(sound, on_error="raise")
        first = next(strict)
        assert len(load_can_log(_DamagedLog.ASC_A_BYTE_MISSING.write(tmp_path))) == 2
        assert [r.levelname for r in caplog.records] == ["WARNING"]
        assert [f.data for f in (first, *strict)] == [bytearray([b]) for b in (1, 255, 2)]
        assert not logging.getLogger("can.io.asc").handlers

    def test_raise_mode_leaves_another_threads_warning_alone(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        """A warning another thread's read gives meanwhile is not this log's."""
        monkeypatch.setattr(can, "LogReader", _ReaderBesideAnother)
        log = _DamagedLog.ASC_A_BYTE_MISSING.write(tmp_path)
        assert [f.data for f in load_can_log(log, on_error="raise")] == [bytearray([7])]

    def test_raise_mode_passes_a_line_that_is_no_frame(
        self, tmp_path: Path, caplog: pytest.LogCaptureFixture
    ) -> None:
        """A status line is mentioned by the library below a warning, and is no damage."""
        caplog.set_level(logging.DEBUG)
        path = tmp_path / "status.trc"
        path.write_text(
            _DamagedLog.TRC_A_BYTE_MISSING.replace("Rx         0100  2", "Warng  FFFFFFFF  4")
        )
        frames = load_can_log(path, on_error="raise")
        assert [f.data for f in frames] == [bytearray([1]), bytearray([2])]
        assert "Unsupported type 'Warng'" in caplog.text

    def test_raise_mode_refuses_when_the_library_is_silenced(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        """With the library's warnings turned off, raise mode says it cannot keep its word."""
        monkeypatch.setattr(logging.getLogger("can.io.asc"), "disabled", True)
        log = _DamagedLog.ASC_A_BYTE_MISSING.write(tmp_path)
        with pytest.raises(ValidationError, match=r"can\.io\.asc"):
            _ = load_can_log(log, on_error="raise")
        assert len(load_can_log(log, on_error="skip")) == 2

    def test_a_byte_count_no_frame_has(self, tmp_path: Path) -> None:
        """Skip mode leaves out a frame of 51 bytes; raise mode refuses it with the bound."""
        path = tmp_path / "count.blf"
        with can.Logger(path) as writer:
            for frame in (
                can.Message(timestamp=1.0, arbitration_id=0x100, dlc=51, data=bytes(8)),
                can.Message(timestamp=2.0, arbitration_id=0x100, data=bytes([7])),
            ):
                writer.on_message_received(frame)
        assert [f.data for f in load_can_log(path, on_error="skip")] == [bytearray([7])]
        refusal = "Invalid byte count: 51 (must be 0-8, 12, 16, 20, 24, 32, 48, or 64)"
        with pytest.raises(ValidationError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")


def _recorded(path: Path) -> Path:
    """Write one frame to *path* with the log library's own writer for its extension."""
    with can.Logger(path) as writer:
        writer.on_message_received(
            can.Message(timestamp=1.0, arbitration_id=0x100, data=bytes([7]), is_extended_id=False)
        )
    return path


class _TextLog(StrEnum):
    """The file name of a log the log library writes as lines of text."""

    ASC = "cut.asc"
    CSV = "cut.csv"
    LOG = "cut.log"
    TRC = "cut.trc"


class _Storage(StrEnum):
    """How a log is stored: as written, or compressed under its name and ``.gz``."""

    PLAIN = ""
    GZIP = ".gz"

    def stored(self, written: Path) -> Path:
        """Return the log as stored: *written* itself, or a compressed copy beside it."""
        if self is _Storage.PLAIN:
            return written
        path = written.with_name(written.name + self)
        _ = path.write_bytes(gzip.compress(written.read_bytes()))
        return path


class TestCutLastLine:
    """Raise mode refuses a text log whose last line has no line end, as a cut recording ends."""

    @pytest.mark.parametrize("storage", _Storage)
    @pytest.mark.parametrize("name", _TextLog)
    def test_raise_mode_refuses_it(self, tmp_path: Path, name: _TextLog, storage: _Storage) -> None:
        """Read whole with its last line end, the log is refused without it in raise mode only."""
        written = _recorded(tmp_path / name)
        path = storage.stored(written)
        assert [f.data for f in load_can_log(path, on_error="raise")] == [bytearray([7])]
        _ = written.write_bytes(written.read_bytes().removesuffix(b"\n"))
        path = storage.stored(written)
        refusal = (
            f"the last line of {path} has no line end: the log may be cut short. "
            + "If the log is whole, end its last line with a line end."
        )
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")
        assert [f.data for f in load_can_log(path, on_error="skip")] == [bytearray([7])]

    @pytest.mark.parametrize("storage", _Storage)
    def test_raise_mode_reads_an_empty_log(self, tmp_path: Path, storage: _Storage) -> None:
        """An empty text log holds no line, so no line is cut."""
        written = tmp_path / "empty.log"
        _ = written.write_bytes(b"")
        assert not load_can_log(storage.stored(written), on_error="raise")


class TestCutBlf:
    """Raise mode refuses a BLF log whose size is not the size its header records.

    A refused header leaves no file open: a file closed only when it is collected
    warns as it goes, and the warning fails the test.
    """

    @pytest.mark.parametrize("storage", _Storage)
    def test_raise_mode_reads_a_sound_one(self, tmp_path: Path, storage: _Storage) -> None:
        """A sound BLF log ends in a byte that is no line end, and is read whole."""
        written = _recorded(tmp_path / "sound.blf")
        assert written.read_bytes()[-1:] != b"\n"
        path = storage.stored(written)
        assert [f.data for f in load_can_log(path, on_error="raise")] == [bytearray([7])]

    @pytest.mark.parametrize("storage", _Storage)
    def test_raise_mode_refuses_a_cut_one(self, tmp_path: Path, storage: _Storage) -> None:
        """A BLF log one byte short of its recorded size is refused with both sizes."""
        written = _recorded(tmp_path / "cut.blf")
        size = len(written.read_bytes())
        _ = written.write_bytes(written.read_bytes()[:-1])
        path = storage.stored(written)
        refusal = (
            f"the header of {path} records {size} bytes, and the log holds {size - 1}: "
            + "the log may be cut short"
        )
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")

    def test_raise_mode_refuses_a_longer_one(self, tmp_path: Path) -> None:
        """A BLF log one byte past its recorded size is refused as unfinished or followed."""
        path = _recorded(tmp_path / "longer.blf")
        size = len(path.read_bytes())
        _ = path.write_bytes(path.read_bytes() + b"\0")
        refusal = (
            f"the header of {path} records {size} bytes, and the log holds {size + 1}: "
            + "the recording may be unfinished, or bytes may follow its end"
        )
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")

    @pytest.mark.filterwarnings("error::ResourceWarning")
    @pytest.mark.filterwarnings("error::pytest.PytestUnraisableExceptionWarning")
    def test_raise_mode_refuses_a_cut_header(self, tmp_path: Path) -> None:
        """A BLF log cut inside its header is refused in the log library's words."""
        path = _recorded(tmp_path / "cut.blf")
        _ = path.write_bytes(path.read_bytes()[:10])
        refusal = (
            f"the log library cannot read the header of {path}: "
            + "unpack requires a buffer of 72 bytes"
        )
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")

    @pytest.mark.filterwarnings("error::ResourceWarning")
    @pytest.mark.filterwarnings("error::pytest.PytestUnraisableExceptionWarning")
    def test_skip_mode_leaves_a_cut_header_to_the_library(self, tmp_path: Path) -> None:
        """Skip mode does not look at a header the library cannot read: the library raises."""
        path = _recorded(tmp_path / "cut.blf")
        _ = path.write_bytes(path.read_bytes()[:10])
        refusal = f"the log library cannot read {path}: unpack requires a buffer of 72 bytes"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="skip")

    @pytest.mark.filterwarnings("error::ResourceWarning")
    @pytest.mark.filterwarnings("error::pytest.PytestUnraisableExceptionWarning")
    @pytest.mark.parametrize("reader", ["load", "iter"])
    def test_the_default_mode_is_skip_mode(
        self, tmp_path: Path, reader: Literal["load", "iter"]
    ) -> None:
        """A reader given no mode leaves a header the library cannot read to the library."""
        path = _recorded(tmp_path / "cut.blf")
        _ = path.write_bytes(path.read_bytes()[:10])
        refusal = f"the log library cannot read {path}: unpack requires a buffer of 72 bytes"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path) if reader == "load" else list(iter_can_log(path))

    @pytest.mark.filterwarnings("error::ResourceWarning")
    @pytest.mark.filterwarnings("error::pytest.PytestUnraisableExceptionWarning")
    def test_raise_mode_refuses_a_header_of_another_format(self, tmp_path: Path) -> None:
        """A file named .blf that does not start as a BLF log is refused in the library's words."""
        path = _recorded(tmp_path / "other.blf")
        _ = path.write_bytes(b"NOPE" + path.read_bytes()[4:])
        refusal = f"the log library cannot read the header of {path}: Unexpected file format"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")


class TestCutCompressed:
    """A compressed log cut in its compressed bytes raises ValueError in both modes."""

    @pytest.mark.parametrize("mode", ["skip", "raise"])
    def test_a_text_log_raises(self, tmp_path: Path, mode: Literal["skip", "raise"]) -> None:
        """The decompressor's early end is a cut log, in the reader's words."""
        written = _recorded(tmp_path / "cut.log")
        path = tmp_path / "cut.log.gz"
        _ = path.write_bytes(gzip.compress(written.read_bytes())[:-6])
        refusal = f"the compressed log {path} ends before its end marker: the log may be cut short"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error=mode)

    @pytest.mark.parametrize("mode", ["skip", "raise"])
    def test_a_blf_log_raises(self, tmp_path: Path, mode: Literal["skip", "raise"]) -> None:
        """A BLF log meets the same early end, past its header, in the reader's words."""
        written = _recorded(tmp_path / "cut.blf")
        path = tmp_path / "cut.blf.gz"
        _ = path.write_bytes(gzip.compress(written.read_bytes())[:-6])
        refusal = f"the compressed log {path} ends before its end marker: the log may be cut short"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error=mode)


class TestDamagedBlf:
    """A BLF log the log library cannot read raises ValueError in both modes, in its words."""

    @pytest.mark.parametrize("mode", ["skip", "raise"])
    def test_a_damaged_container_raises(
        self, tmp_path: Path, mode: Literal["skip", "raise"]
    ) -> None:
        """A changed first byte of a container's compressed data fails its decompression.

        The file header is 144 bytes, and a container's compressed data starts 32
        bytes into the container's object.
        """
        path = _recorded(tmp_path / "damaged.blf")
        raw = bytearray(path.read_bytes())
        raw[raw.index(b"LOBJ", 144) + 32] ^= 0xFF
        _ = path.write_bytes(raw)
        refusal = (
            f"the log library cannot read {path}: "
            + "Error -3 while decompressing data: incorrect header check"
        )
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error=mode)

    def test_a_byte_past_the_last_object_raises(self, tmp_path: Path) -> None:
        """Skip mode meets one byte past the last object, too short for an object's header."""
        path = _recorded(tmp_path / "longer.blf")
        _ = path.write_bytes(path.read_bytes() + b"\0")
        refusal = f"the log library cannot read {path}: unpack requires a buffer of 16 bytes"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="skip")

    def test_bytes_of_no_object_raise_with_the_errors_name(self, tmp_path: Path) -> None:
        """Skip mode meets bytes that start no object, and the error is named.

        The library gives no words for this error.
        """
        path = _recorded(tmp_path / "longer.blf")
        _ = path.write_bytes(path.read_bytes() + bytes(range(7, 107)))
        refusal = f"the log library cannot read {path}: BLFParseError"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="skip")


# A byte's place in a log, counted from 0 in its decompressed bytes.
_Place = NewType("_Place", int)


class _Field(IntEnum):
    """A byte of the one-frame BLF log :func:`_recorded` writes, in a field the walk reads.

    The file header is 144 bytes, its header size at bytes 4 to 7 and the size
    it records at 16 to 23; the one container follows, 65 bytes and one of padding.
    """

    HEADER_SIZE_LOW = 4
    HEADER_SIZE_HIGH = 7
    RECORDED_SIZE_LOW = 16
    SIGNATURE = 144
    OBJECT_SIZE_LOW = 152
    OBJECT_SIZE_HIGH = 155
    OBJECT_TYPE = 156

    def changed(self, path: Path) -> Path:
        """Change every bit of this byte of the log at *path*, and return *path*."""
        raw = bytearray(path.read_bytes())
        raw[self] ^= 0xFF
        _ = path.write_bytes(raw)
        return path


class TestBrokenBlf:
    """A BLF log whose objects do not chain from its header to its end is refused.

    Raise mode refuses it always; skip mode when the log's size is the one its
    header records, so a cut log still gives the frames before its cut.
    """

    @pytest.mark.parametrize("mode", ["skip", "raise"])
    @pytest.mark.parametrize("storage", _Storage)
    @pytest.mark.parametrize(
        ("field", "where"),
        [
            # 144 with every bit changed is 111: inside the header.
            (_Field.HEADER_SIZE_LOW, _Place(111)),
            # 144 with every bit of its high byte changed: past the log's end.
            (_Field.HEADER_SIZE_HIGH, _Place(0xFF000090)),
            (_Field.SIGNATURE, _Place(144)),
            # An object that ends past the log's end breaks where it starts.
            (_Field.OBJECT_SIZE_HIGH, _Place(144)),
            # An object that is no container, which the library skips.
            (_Field.OBJECT_TYPE, _Place(144)),
        ],
    )
    def test_both_modes_name_the_break(
        self,
        tmp_path: Path,
        storage: _Storage,
        field: _Field,
        where: _Place,
        mode: Literal["skip", "raise"],
    ) -> None:
        """The break is the first object the log does not hold whole, counted decompressed."""
        path = storage.stored(field.changed(_recorded(tmp_path / "broken.blf")))
        refusal = f"the objects of {path} break at byte {where}: the log may be damaged"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error=mode)

    @pytest.mark.parametrize("mode", ["skip", "raise"])
    @pytest.mark.parametrize(("size", "where"), [(15, _Place(144)), (16, _Place(160))])
    def test_an_object_under_16_bytes_breaks(
        self,
        tmp_path: Path,
        size: Literal[15, 16],
        where: _Place,
        mode: Literal["skip", "raise"],
    ) -> None:
        """An object's size counts its 16-byte header, so a size under 16 breaks where it starts.

        A size of 16 is taken whole, and the chain breaks at the next object, which
        starts inside the container's own bytes.
        """
        path = _recorded(tmp_path / "broken.blf")
        raw = bytearray(path.read_bytes())
        raw[_Field.OBJECT_SIZE_LOW : _Field.OBJECT_SIZE_HIGH + 1] = size.to_bytes(4, "little")
        _ = path.write_bytes(raw)
        refusal = f"the objects of {path} break at byte {where}: the log may be damaged"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error=mode)

    @pytest.mark.parametrize("storage", _Storage)
    def test_skip_mode_reads_a_cut_log_to_its_cut(self, tmp_path: Path, storage: _Storage) -> None:
        """A log cut inside its last container breaks there: skip mode reads the frames before."""
        written = _chain(tmp_path / "cut.blf")
        _ = written.write_bytes(written.read_bytes()[:-10])
        path = storage.stored(written)
        assert [f.data for f in load_can_log(path, on_error="skip")] == _CHAIN[:-1]

    @pytest.mark.parametrize("mode", ["skip", "raise"])
    def test_a_header_size_inside_the_header_layout(
        self, tmp_path: Path, mode: Literal["skip", "raise"]
    ) -> None:
        """A header size of 64, short of the 72 bytes the library reads, breaks at byte 64."""
        path = _recorded(tmp_path / "broken.blf")
        raw = bytearray(path.read_bytes())
        raw[_Field.HEADER_SIZE_LOW] = 64
        _ = path.write_bytes(raw)
        refusal = f"the objects of {path} break at byte 64: the log may be damaged"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error=mode)

    def test_skip_mode_reads_no_frame_past_a_short_header_in_a_cut_log(
        self, tmp_path: Path
    ) -> None:
        """In a cut log, the library reads from a header size of 64, asks for a negative count.

        A negative count reads to the log's end, as for any file, so the library
        finds no object, which skip mode gives as no frame.
        """
        path = _recorded(tmp_path / "broken.blf")
        raw = bytearray(path.read_bytes())
        raw[_Field.HEADER_SIZE_LOW] = 64
        _ = path.write_bytes(raw[:-1])
        assert not load_can_log(path, on_error="skip")

    @pytest.mark.parametrize("mode", ["skip", "raise"])
    def test_bytes_too_few_for_an_object_break(
        self, tmp_path: Path, mode: Literal["skip", "raise"]
    ) -> None:
        """Bytes after the last object, too few for an object's header, break where they start.

        The size the header records counts them, so the sizes agree.
        """
        path = _recorded(tmp_path / "longer.blf")
        raw = bytearray(path.read_bytes())
        end = len(raw)
        raw[_Field.RECORDED_SIZE_LOW] += 5
        _ = path.write_bytes(raw + bytes(5))
        refusal = f"the objects of {path} break at byte {end}: the log may be damaged"
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error=mode)

    @pytest.mark.parametrize("storage", _Storage)
    def test_raise_mode_reads_a_chain_of_containers(
        self, tmp_path: Path, storage: _Storage
    ) -> None:
        """Small containers make a chain of several, padded by one to three bytes, read whole."""
        path = storage.stored(_chain(tmp_path / "chain.blf"))
        assert [f.data for f in load_can_log(path, on_error="raise")] == _CHAIN

    @pytest.mark.parametrize("storage", _Storage)
    def test_raise_mode_reads_a_log_of_no_frame(self, tmp_path: Path, storage: _Storage) -> None:
        """A log of no frame is its header alone, and its chain of no object is whole."""
        written = tmp_path / "none.blf"
        with can.Logger(written):
            pass
        assert not load_can_log(storage.stored(written), on_error="raise")


# The frames' data of :func:`_chain`'s log, one more byte in each.
_CHAIN = [bytearray([n] * (n + 1)) for n in range(5)]


def _chain(path: Path) -> Path:
    """Write :data:`_CHAIN` to *path* in containers of at most 64 bytes: four, each padded."""
    writer = can.BLFWriter(path, max_container_size=64)
    for n, data in enumerate(_CHAIN):
        writer.on_message_received(
            can.Message(timestamp=1.0 + n, arbitration_id=0x100, data=data, is_extended_id=False)
        )
    writer.stop()
    return path


# Reads the log its first argument names in the mode its second names, under a cap of
# 1 GiB on the process's address space, and prints the frames' count or the refusal.
_CAPPED_READ = """
import resource, sys
from aletheia.can_log import load_can_log
resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))
try:
    print(len(load_can_log(sys.argv[1], on_error=sys.argv[2])))
except ValueError as exc:
    print(exc)
"""


class TestDamagedSizeField:
    """A damaged size field asks for no more memory than the log holds.

    The log library asks for as many bytes as the field names, up to 4 GiB: the
    header size when it reads the header, an object's size when it reads the
    object.  A child process capped at 1 GiB reads the log, importing the reader
    the test imports.
    """

    @pytest.mark.process("only a process of its own can have its address space capped")
    @pytest.mark.parametrize("storage", _Storage)
    @pytest.mark.parametrize("mode", ["skip", "raise"])
    def test_a_damaged_header_size(
        self, tmp_path: Path, storage: _Storage, mode: Literal["skip", "raise"]
    ) -> None:
        """The header is read before the walk, which then breaks where the header size points."""
        path = storage.stored(_Field.HEADER_SIZE_HIGH.changed(_recorded(tmp_path / "damaged.blf")))
        refusal = f"the objects of {path} break at byte 4278190224: the log may be damaged"
        assert _capped_read(path, mode) == refusal + "\n"

    @pytest.mark.process("only a process of its own can have its address space capped")
    @pytest.mark.parametrize("storage", _Storage)
    def test_a_damaged_object_size_in_a_cut_log(self, tmp_path: Path, storage: _Storage) -> None:
        """Cut by its last padding byte, the log is read in skip mode, the object to its end."""
        written = _Field.OBJECT_SIZE_HIGH.changed(_recorded(tmp_path / "damaged.blf"))
        _ = written.write_bytes(written.read_bytes()[:-1])
        assert _capped_read(storage.stored(written), "skip") == "1\n"


# A compressed text log of 1 GiB of zero bytes with no line end: 16 compressed
# members of 64 MiB each, about 5 MB on disk.
_LARGE_MEMBERS = 16
_LARGE_MEMBER = 64 << 20


@pytest.mark.process("only a process of its own can have its address space capped")
def test_a_large_compressed_log_without_a_last_line_end_is_refused(tmp_path: Path) -> None:
    """The line-end check reads a compressed log in pieces, so a large one asks little memory.

    Under a 1 GiB cap, a 1 GiB log is read to its last byte and refused as cut short.
    """
    path = tmp_path / "large.log.gz"
    packer = zlib.compressobj(1, zlib.DEFLATED, 31)
    member = packer.compress(bytes(_LARGE_MEMBER)) + packer.flush()
    _ = path.write_bytes(member * _LARGE_MEMBERS)
    refusal = (
        f"the last line of {path} has no line end: the log may be cut short. "
        + "If the log is whole, end its last line with a line end."
    )
    assert _capped_read(path, "raise") == refusal + "\n"


def _capped_read(path: Path, mode: Literal["skip", "raise"]) -> Prose:
    """Run :data:`_CAPPED_READ` on *path* in *mode*: give what it prints, its exit checked."""
    package = Path(aletheia.__file__).parents[1]
    done = subprocess.run(
        [sys.executable, "-c", _CAPPED_READ, str(path), mode],
        capture_output=True,
        text=True,
        check=False,
        env={**os.environ, "PYTHONPATH": str(package)},
    )
    assert (done.returncode, done.stderr) == (0, "")
    return Prose(done.stdout)


# A compressed text log of 16 MiB once decompressed: one line, repeated.
_REPEATED_LINE = b"(0.000000) can0 123#00\n"
_REPEATED_SIZE = 16 << 20


def test_a_compressed_logs_last_line_end_is_checked_in_pieces(tmp_path: Path) -> None:
    """Reading a compressed log's first frame holds less than an eighth of the log in memory.

    The line-end check decompresses the log to its last byte before the first
    frame, a piece at a time, so the peak memory Python traces stays under an
    eighth of the log's decompressed size.
    """
    content = _REPEATED_LINE * (_REPEATED_SIZE // len(_REPEATED_LINE))
    path = tmp_path / "repeated.log.gz"
    _ = path.write_bytes(gzip.compress(content))
    bound = len(content) // 8
    del content
    tracemalloc.start()
    try:
        _ = next(iter_can_log(path, on_error="raise"))
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    assert peak < bound, f"peak {peak} bytes, bound {bound} bytes"


class _ShoutedLog(StrEnum):
    """The file name of a log whose suffixes are not all in lower case."""

    ASC = "shout.ASC"
    TRC = "shout.Trc"
    BLF = "shout.BLF"
    LOG_GZ = "shout.LOG.GZ"
    ASC_GZ = "shout.asc.GZ"
    BLF_GZ = "shout.BLF.gz"

    def stored(self, folder: Path, *, cut: bool) -> Path:
        """Write one frame under this name as the log library writes it, its last byte cut or not.

        Returns the path of the log.
        """
        compressed = self.lower().endswith(".gz")
        form = Path(self.lower().removesuffix(".gz")).suffix
        body = _recorded(folder / f"written{form}").read_bytes()
        if cut:
            body = body[:-1]
        path = folder / self
        _ = path.write_bytes(gzip.compress(body) if compressed else body)
        return path


class TestSuffixCase:
    """A log whose suffixes are in upper case is read as the log library reads it."""

    @pytest.mark.parametrize("name", _ShoutedLog)
    def test_a_sound_one_is_read(self, tmp_path: Path, name: _ShoutedLog) -> None:
        """Both modes read the frame."""
        path = name.stored(tmp_path, cut=False)
        for mode in ("skip", "raise"):
            assert [f.data for f in load_can_log(path, on_error=mode)] == [bytearray([7])]

    @pytest.mark.parametrize(
        "name", [_ShoutedLog.ASC, _ShoutedLog.TRC, _ShoutedLog.LOG_GZ, _ShoutedLog.ASC_GZ]
    )
    def test_a_cut_text_log_is_refused(self, tmp_path: Path, name: _ShoutedLog) -> None:
        """Raise mode refuses a text log whose last line end is cut."""
        path = name.stored(tmp_path, cut=True)
        refusal = (
            f"the last line of {path} has no line end: the log may be cut short. "
            + "If the log is whole, end its last line with a line end."
        )
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")

    @pytest.mark.parametrize("name", [_ShoutedLog.BLF, _ShoutedLog.BLF_GZ])
    def test_a_cut_blf_log_is_refused(self, tmp_path: Path, name: _ShoutedLog) -> None:
        """Raise mode refuses a BLF log one byte short of the size its header records."""
        size = len(_recorded(tmp_path / "measured.blf").read_bytes())
        path = name.stored(tmp_path, cut=True)
        refusal = (
            f"the header of {path} records {size} bytes, and the log holds {size - 1}: "
            + "the log may be cut short"
        )
        with pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"):
            _ = load_can_log(path, on_error="raise")
