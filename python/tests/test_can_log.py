# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Unit tests for CAN log reader.

Tests cover:
- Timestamp conversion: seconds (float) to microseconds (int)
- Data normalization: pad/truncate to DLC bytes
- Frame filtering: error/remote frames skipped or kept
- File validation: missing files, unsupported extensions
- Extension detection: .asc.gz stripped to .asc, a suffix read without case
- Round-trip: write ASC with python-can, read back with load_can_log
- Lazy iteration: iter_can_log matches load_can_log
- Frame kinds: an error frame and a remote frame in a text log and a BLF log
"""

import inspect
import re
from enum import StrEnum
from pathlib import Path
from typing import Literal, TypedDict, Unpack

import can
import pytest

from aletheia import CANFrameTuple, ValidationError
from aletheia.can_log import (
    convert_message,
    effective_extension,
    iter_can_log,
    load_can_log,
    normalize_data,
    timestamp_to_us,
    validate_path,
)
from aletheia.types import DLCCode

# ============================================================================
# Timestamp conversion
# ============================================================================


class TestTimestampConversion:
    """Test timestamp_to_us: float seconds -> int microseconds."""

    def test_zero(self) -> None:
        """Verify zero."""
        assert timestamp_to_us(0.0) == 0

    def test_one_second(self) -> None:
        """Verify one second."""
        assert timestamp_to_us(1.0) == 1_000_000

    def test_one_microsecond(self) -> None:
        """Verify one microsecond."""
        assert timestamp_to_us(0.000001) == 1

    def test_fractional(self) -> None:
        """Verify fractional."""
        assert timestamp_to_us(1.5) == 1_500_000

    def test_large_timestamp(self) -> None:
        """Verify large timestamp."""
        assert timestamp_to_us(3600.0) == 3_600_000_000

    def test_nan_raises_value_error(self) -> None:
        """A NaN timestamp raises ValueError — no microsecond value exists."""
        with pytest.raises(ValueError, match="non-finite"):
            timestamp_to_us(float("nan"))

    def test_positive_infinity_raises_value_error(self) -> None:
        """+inf raises the same ValueError class as NaN (shared fate)."""
        with pytest.raises(ValueError, match="non-finite"):
            timestamp_to_us(float("inf"))

    def test_negative_infinity_raises_value_error(self) -> None:
        """-inf raises the same ValueError class as NaN (shared fate)."""
        with pytest.raises(ValueError, match="non-finite"):
            timestamp_to_us(float("-inf"))


# ============================================================================
# Data normalization
# ============================================================================


class TestNormalizeData:
    """Test normalize_data: pad/truncate to DLC bytes."""

    def test_exact_length_passthrough(self) -> None:
        """Verify exact length passthrough."""
        data = bytearray([1, 2, 3, 4, 5, 6, 7, 8])
        result = normalize_data(data, 8)
        assert result == bytearray([1, 2, 3, 4, 5, 6, 7, 8])
        assert isinstance(result, bytearray)

    def test_returns_copy(self) -> None:
        """Verify returns copy."""
        data = bytearray([1, 2, 3, 4, 5, 6, 7, 8])
        result = normalize_data(data, 8)
        assert result is not data

    def test_short_padded_with_zeros(self) -> None:
        """Verify short padded with zeros."""
        data = bytearray([0xAA, 0xBB, 0xCC])
        result = normalize_data(data, 8)
        assert result == bytearray([0xAA, 0xBB, 0xCC, 0, 0, 0, 0, 0])

    def test_long_truncated(self) -> None:
        """Verify long truncated."""
        data = bytearray([1, 2, 3, 4, 5, 6, 7, 8, 9, 10])
        result = normalize_data(data, 8)
        assert result == bytearray([1, 2, 3, 4, 5, 6, 7, 8])

    def test_none_returns_zeros(self) -> None:
        """Verify none returns zeros."""
        result = normalize_data(None, 8)
        assert result == bytearray(8)

    def test_empty_padded(self) -> None:
        """Verify empty padded."""
        result = normalize_data(bytearray(), 8)
        assert result == bytearray(8)

    def test_canfd_12_bytes(self) -> None:
        """Verify canfd 12 bytes."""
        data = bytearray(range(12))
        result = normalize_data(data, 12)
        assert result == data
        assert len(result) == 12

    def test_canfd_64_bytes(self) -> None:
        """Verify canfd 64 bytes."""
        data = bytearray(range(64))
        result = normalize_data(data, 64)
        assert result == data
        assert len(result) == 64

    def test_dlc_zero(self) -> None:
        """Verify dlc zero."""
        result = normalize_data(bytearray(), 0)
        assert result == bytearray()

    def test_none_with_dlc_zero(self) -> None:
        """Verify none with dlc zero."""
        result = normalize_data(None, 0)
        assert result == bytearray()


# ============================================================================
# Frame filtering
# ============================================================================


class _MsgOverrides(TypedDict, total=False):
    """Per-field overrides for :meth:`TestFrameFiltering._make_msg`."""

    data: bytearray
    timestamp: float
    arb_id: int
    dlc: int
    is_error: bool
    is_remote: bool
    is_extended: bool


class TestFrameFiltering:
    """Test convert_message: skip/keep error and remote frames."""

    @staticmethod
    def _make_msg(**overrides: Unpack[_MsgOverrides]) -> can.Message:
        """Build a ``can.Message`` with test-friendly defaults; kwargs override."""
        data = overrides.get("data")
        if data is None:
            data = bytearray(8)
        dlc = overrides.get("dlc")
        msg = can.Message()
        msg.timestamp = overrides.get("timestamp", 1.0)
        msg.arbitration_id = overrides.get("arb_id", 0x100)
        msg.data = data
        msg.dlc = len(data) if dlc is None else dlc
        msg.is_error_frame = overrides.get("is_error", False)
        msg.is_remote_frame = overrides.get("is_remote", False)
        msg.is_extended_id = overrides.get("is_extended", False)
        return msg

    def test_normal_frame_converted(self) -> None:
        """Verify normal frame converted."""
        msg = self._make_msg(data=bytearray([0xDE, 0xAD, 0, 0, 0, 0, 0, 0]))
        result = convert_message(msg, skip_error_frames=True, skip_remote_frames=True)
        assert result is not None
        assert result.timestamp == 1_000_000
        assert result.can_id == 0x100
        assert result.dlc == 8
        assert result.data == bytearray([0xDE, 0xAD, 0, 0, 0, 0, 0, 0])
        assert result.extended is False
        # CAN 2.0B frame — BRS/ESI must be None on the wire and in the
        # NamedTuple shape.
        assert result.brs is None
        assert result.esi is None

    def test_error_frame_skipped(self) -> None:
        """Verify error frame skipped."""
        msg = self._make_msg(is_error=True)
        result = convert_message(msg, skip_error_frames=True, skip_remote_frames=True)
        assert result is None

    def test_error_frame_kept(self) -> None:
        """Verify error frame kept."""
        msg = self._make_msg(is_error=True)
        result = convert_message(msg, skip_error_frames=False, skip_remote_frames=True)
        assert result is not None

    def test_remote_frame_skipped(self) -> None:
        """Verify remote frame skipped."""
        msg = self._make_msg(is_remote=True)
        result = convert_message(msg, skip_error_frames=True, skip_remote_frames=True)
        assert result is None

    def test_remote_frame_kept(self) -> None:
        """Verify remote frame kept."""
        msg = self._make_msg(is_remote=True)
        result = convert_message(msg, skip_error_frames=True, skip_remote_frames=False)
        assert result is not None

    def test_extended_id_preserved(self) -> None:
        """Verify extended id preserved."""
        msg = self._make_msg(arb_id=0x18FEF100, is_extended=True)
        result = convert_message(msg, skip_error_frames=True, skip_remote_frames=True)
        assert result is not None
        assert result[1] == 0x18FEF100

    def test_dlc_preserved(self) -> None:
        """Verify dlc preserved."""
        msg = self._make_msg(data=bytearray(12), dlc=12)
        result = convert_message(msg, skip_error_frames=True, skip_remote_frames=True)
        assert result is not None
        assert result[2] == 9  # DLC code for 12-byte CAN-FD payload
        assert len(result[3]) == 12


# ============================================================================
# File validation
# ============================================================================


class TestFileValidation:
    """Test file path and extension validation."""

    def test_file_not_found(self, tmp_path: Path) -> None:
        """Verify file not found."""
        with pytest.raises(FileNotFoundError, match="not found"):
            load_can_log(tmp_path / "nonexistent.asc")

    def test_unsupported_extension(self, tmp_path: Path) -> None:
        """An extension the log library does not read is refused, naming the ones it reads."""
        bad_file = tmp_path / "data.xyz"
        bad_file.touch()
        with pytest.raises(ValidationError) as refused:
            load_can_log(bad_file)
        assert str(refused.value) == (
            "Unsupported CAN log format '.xyz'. Supported: .asc, .blf, .csv, .db, .log, .mf4, .trc"
        )

    def test_string_path_accepted(self, tmp_path: Path) -> None:
        """Verify string path accepted."""
        bad_file = tmp_path / "data.xyz"
        bad_file.touch()
        with pytest.raises(ValidationError, match="Unsupported"):
            load_can_log(str(bad_file))


# ============================================================================
# Extension detection
# ============================================================================


class TestExtensionDetection:
    """Test effective_extension: .asc.gz -> .asc."""

    def test_simple_extension(self) -> None:
        """Verify simple extension."""
        assert effective_extension(Path("data.asc")) == ".asc"

    def test_gz_stripped(self) -> None:
        """Verify gz stripped."""
        assert effective_extension(Path("data.asc.gz")) == ".asc"

    def test_blf_gz(self) -> None:
        """Verify blf gz."""
        assert effective_extension(Path("log.blf.gz")) == ".blf"

    def test_no_extension(self) -> None:
        """Verify no extension."""
        assert effective_extension(Path("data")) == ""

    def test_any_case(self) -> None:
        """The extension is read without case, as the log library reads it."""
        names = ("DATA.ASC", "Data.Trc", "data.ASC.GZ", "data.blf.GZ", "data.LOG.gz", "data.GZ")
        extensions = [".asc", ".trc", ".asc", ".blf", ".log", ".gz"]
        assert [effective_extension(Path(name)) for name in names] == extensions

    def test_path_validation_accepts_gz(self, tmp_path: Path) -> None:
        """Verify path validation accepts gz."""
        gz_file = tmp_path / "data.asc.gz"
        gz_file.touch()
        # Should not raise (extension is valid)
        validate_path(gz_file)


# ============================================================================
# Round-trip: write ASC, read back
# ============================================================================


class TestLoadCanLog:
    """Write temporary ASC files, read back with load_can_log."""

    @staticmethod
    def _write_asc(path: Path, messages: list[can.Message]) -> None:
        writer = can.ASCWriter(str(path))
        for msg in messages:
            writer.on_message_received(msg)
        writer.stop()

    def test_single_frame(self, tmp_path: Path) -> None:
        """Verify single frame."""
        asc_file = tmp_path / "single.asc"
        msg = can.Message(
            timestamp=1.5,
            arbitration_id=0x100,
            data=bytearray([0xDE, 0xAD, 0xBE, 0xEF, 0, 0, 0, 0]),
            is_extended_id=False,
        )
        self._write_asc(asc_file, [msg])

        frames = load_can_log(asc_file)
        assert len(frames) == 1
        frame = frames[0]
        # ASC uses relative timestamps (first message is t=0), so we only
        # verify CAN ID, DLC, and data survive the round-trip.
        assert frame.can_id == 0x100
        assert frame.dlc == 8
        assert frame.data == bytearray([0xDE, 0xAD, 0xBE, 0xEF, 0, 0, 0, 0])
        assert isinstance(frame.data, bytearray)

    def test_relative_timestamps(self, tmp_path: Path) -> None:
        """Verify relative timing is preserved across messages."""
        asc_file = tmp_path / "timing.asc"
        messages = [
            can.Message(
                timestamp=10.0, arbitration_id=0x100, data=bytearray(8), is_extended_id=False
            ),
            can.Message(
                timestamp=10.5, arbitration_id=0x100, data=bytearray(8), is_extended_id=False
            ),
        ]
        self._write_asc(asc_file, messages)

        frames = load_can_log(asc_file)
        assert len(frames) == 2
        delta_us = frames[1].timestamp - frames[0].timestamp
        assert delta_us == 500_000

    def test_multiple_frames(self, tmp_path: Path) -> None:
        """Verify multiple frames."""
        asc_file = tmp_path / "multi.asc"
        messages = [
            can.Message(
                timestamp=float(i),
                arbitration_id=0x100 + i,
                data=bytearray([i, 0, 0, 0, 0, 0, 0, 0]),
                is_extended_id=False,
            )
            for i in range(5)
        ]
        self._write_asc(asc_file, messages)

        frames = load_can_log(asc_file)
        assert len(frames) == 5
        for i, frame in enumerate(frames):
            assert frame.can_id == 0x100 + i
            assert frame.data[0] == i

    def test_error_frames_skipped_by_default(self, tmp_path: Path) -> None:
        """Verify error frames skipped by default."""
        asc_file = tmp_path / "errors.asc"
        messages = [
            can.Message(
                timestamp=1.0,
                arbitration_id=0x100,
                data=bytearray(8),
                is_extended_id=False,
            ),
            can.Message(
                timestamp=2.0,
                arbitration_id=0x100,
                data=bytearray(8),
                is_error_frame=True,
                is_extended_id=False,
            ),
            can.Message(
                timestamp=3.0,
                arbitration_id=0x200,
                data=bytearray(8),
                is_extended_id=False,
            ),
        ]
        self._write_asc(asc_file, messages)

        frames = load_can_log(asc_file)
        assert len(frames) == 2

    def test_short_data_padded(self, tmp_path: Path) -> None:
        """Verify short data padded."""
        asc_file = tmp_path / "short.asc"
        msg = can.Message(
            timestamp=1.0,
            arbitration_id=0x100,
            data=bytearray([0xAA, 0xBB]),
            is_extended_id=False,
        )
        self._write_asc(asc_file, [msg])

        frames = load_can_log(asc_file)
        assert len(frames) == 1
        # python-can sets dlc = len(data) = 2, so data stays 2 bytes
        assert len(frames[0][3]) == frames[0][2]


# ============================================================================
# Non-finite log timestamps — skip totality
# ============================================================================

# candump .log line format; the middle line's timestamp is the probe value.
_CANDUMP_WITH_TIMESTAMP = """\
(1.000000) can0 100#DEADBEEF00000000
({ts}) can0 100#DEADBEEF00000000
(2.000000) can0 100#DEADBEEF00000000
"""


class TestNonFiniteLogTimestamps:
    """NaN and ±infinity timestamps share a fate in each ``on_error`` mode.

    A candump line carries its timestamp as a float literal, so a corrupt
    log can hand python-can ``nan``, ``±inf``, or an overflowing literal
    that floats to ``inf``.  Skip mode drops the corrupt frame and keeps
    the finite neighbours; raise mode propagates the ``ValueError`` that
    ``timestamp_to_us`` raises for every non-finite value.
    """

    @staticmethod
    def _write_log(path: Path, ts: str) -> None:
        path.write_text(_CANDUMP_WITH_TIMESTAMP.format(ts=ts))

    @pytest.mark.parametrize("ts", ["nan", "inf", "-inf", "1e400"])
    def test_skip_mode_drops_the_corrupt_frame(self, tmp_path: Path, ts: str) -> None:
        """Skip mode keeps the finite frames and drops the non-finite one."""
        log = tmp_path / "corrupt.log"
        self._write_log(log, ts)
        frames = list(iter_can_log(log, on_error="skip"))
        assert [f.timestamp for f in frames] == [1_000_000, 2_000_000]

    @pytest.mark.parametrize("ts", ["nan", "inf", "-inf", "1e400"])
    def test_raise_mode_raises_value_error(self, tmp_path: Path, ts: str) -> None:
        """Raise mode propagates ValueError for every non-finite timestamp."""
        log = tmp_path / "corrupt.log"
        self._write_log(log, ts)
        with pytest.raises(ValueError, match="non-finite"):
            list(iter_can_log(log, on_error="raise"))


# ============================================================================
# What a log's own lines are read as
# ============================================================================


class _ErrorLine(StrEnum):
    """One candump line per class of error frame, its bytes as ``linux/can/error.h`` assigns them.

    The class is in the identifier, its detail in the data.
    """

    LOST_ARBITRATION = "20000002#0500000000000000"
    RECEIVE_BUFFER_OVERFLOW = "20000004#0001000000000000"
    PROTOCOL_VIOLATION = "20000008#0000040000000000"
    NO_ACKNOWLEDGEMENT = "20000020#0000000000000000"
    BUS_OFF = "20000040#0000000000000000"
    BUS_ERROR = "20000088#0000040000000000"
    CONTROLLER_RESTARTED = "20000100#0000000000000000"
    ERROR_PASSIVE_WITH_COUNTERS = "20000204#0030000000000088"


class TestRecordedLines:
    """A log's error frames carry no data, and its first frame is read."""

    @pytest.mark.parametrize("line", _ErrorLine)
    def test_candump_error_frame_is_no_data_frame(self, tmp_path: Path, line: _ErrorLine) -> None:
        """An error frame of any class is left out, and the frames around it stay."""
        log = tmp_path / "drive.log"
        log.write_text(f"(1.0) can0 100#01\n(1.5) can0 {line}\n(2.0) can0 100#02\n")
        assert [(f.timestamp, f.can_id, f.data) for f in load_can_log(log)] == [
            (1_000_000, 0x100, bytearray([1])),
            (2_000_000, 0x100, bytearray([2])),
        ]

    def test_asc_first_frame_is_read_without_the_events_line(self, tmp_path: Path) -> None:
        """A header with no ``internal events logged`` line costs no frame."""
        log = tmp_path / "drive.asc"
        log.write_text(
            "date Sat Dec 20 10:00:00.000 2026\n"
            + "base hex  timestamps absolute\n"
            + "   1.000000 1  100             Rx   d 1 01\n"
            + "   2.000000 1  100             Rx   d 1 02\n"
        )
        assert [(f.can_id, f.data) for f in load_can_log(log)] == [
            (0x100, bytearray([1])),
            (0x100, bytearray([2])),
        ]


# ============================================================================
# Lazy iteration
# ============================================================================


class TestIterCanLog:
    """Test iter_can_log returns same results as load_can_log."""

    @staticmethod
    def _write_asc(path: Path, messages: list[can.Message]) -> None:
        writer = can.ASCWriter(str(path))
        for msg in messages:
            writer.on_message_received(msg)
        writer.stop()

    def test_matches_load(self, tmp_path: Path) -> None:
        """Verify matches load."""
        asc_file = tmp_path / "iter.asc"
        messages = [
            can.Message(
                timestamp=float(i),
                arbitration_id=0x100,
                data=bytearray([i, 0, 0, 0, 0, 0, 0, 0]),
                is_extended_id=False,
            )
            for i in range(10)
        ]
        self._write_asc(asc_file, messages)

        eager = load_can_log(asc_file)
        lazy = list(iter_can_log(asc_file))
        assert eager == lazy

    def test_is_lazy(self, tmp_path: Path) -> None:
        """Verify is lazy."""
        asc_file = tmp_path / "lazy.asc"
        messages = [
            can.Message(
                timestamp=float(i),
                arbitration_id=0x100,
                data=bytearray(8),
                is_extended_id=False,
            )
            for i in range(100)
        ]
        self._write_asc(asc_file, messages)

        count = 0
        for _ in iter_can_log(asc_file):
            count += 1
            if count >= 5:
                break
        assert count == 5


# ============================================================================
# Frame kinds
# ============================================================================

_DATA = can.Message(
    timestamp=0.0, arbitration_id=0x100, data=bytearray(range(1, 9)), is_extended_id=False
)
_ERROR = can.Message(
    timestamp=0.25, arbitration_id=0, dlc=0, is_error_frame=True, is_extended_id=False
)
_REMOTE = can.Message(
    timestamp=0.5, arbitration_id=0x200, dlc=2, is_remote_frame=True, is_extended_id=False
)
_DATA_FRAME = CANFrameTuple(
    timestamp=0,
    can_id=0x100,
    dlc=DLCCode(8),
    data=bytearray(range(1, 9)),
    extended=False,
    brs=None,
    esi=None,
)

type _Reader = Literal["load", "iter"]


def _kinds(folder: Path, suffix: Literal[".asc", ".blf"]) -> Path:
    """Write a data frame, an error frame and a remote frame to a log of *suffix* in *folder*."""
    path = folder / f"kinds{suffix}"
    writer = can.Logger(path)
    for msg in (_DATA, _ERROR, _REMOTE):
        writer.on_message_received(msg)
    writer.stop()
    return path


def _read(
    reader: _Reader, path: Path, *, skip_error_frames: bool, skip_remote_frames: bool
) -> list[CANFrameTuple]:
    """Read *path* with *reader*, skipping the frames the flags name."""
    if reader == "load":
        return load_can_log(
            path, skip_error_frames=skip_error_frames, skip_remote_frames=skip_remote_frames
        )
    return list(
        iter_can_log(
            path, skip_error_frames=skip_error_frames, skip_remote_frames=skip_remote_frames
        )
    )


@pytest.mark.parametrize("suffix", [".asc", ".blf"])
class TestFrameKinds:
    """Each reader leaves out error frames and remote frames unless the caller keeps them."""

    def test_load_leaves_them_out_by_default(
        self, tmp_path: Path, suffix: Literal[".asc", ".blf"]
    ) -> None:
        """With no flag given, load_can_log gives the data frame alone."""
        assert load_can_log(_kinds(tmp_path, suffix)) == [_DATA_FRAME]

    def test_iter_leaves_them_out_by_default(
        self, tmp_path: Path, suffix: Literal[".asc", ".blf"]
    ) -> None:
        """With no flag given, iter_can_log gives the data frame alone."""
        assert list(iter_can_log(_kinds(tmp_path, suffix))) == [_DATA_FRAME]

    @pytest.mark.parametrize(("skip_error", "skip_remote"), [(False, True), (True, False)])
    def test_load_gives_what_iter_gives(
        self,
        tmp_path: Path,
        suffix: Literal[".asc", ".blf"],
        *,
        skip_error: bool,
        skip_remote: bool,
    ) -> None:
        """Given the same flags, load_can_log gives the frames iter_can_log gives."""
        path = _kinds(tmp_path, suffix)
        loaded = _read("load", path, skip_error_frames=skip_error, skip_remote_frames=skip_remote)
        iterated = _read("iter", path, skip_error_frames=skip_error, skip_remote_frames=skip_remote)
        assert loaded == iterated


# ============================================================================
# Docstrings
# ============================================================================


@pytest.mark.parametrize("reader", [load_can_log, iter_can_log])
def test_docstring_names_the_tuple_fields(reader: object) -> None:
    """The field list a reader's docstring gives is the tuple's own, in order."""
    doc = inspect.getdoc(reader) or ""
    stated = re.search(r"``CANFrameTuple`` \(([^)]*)\)", doc)
    assert stated is not None
    fields = [f.strip() for f in stated.group(1).split(",")]
    assert fields == list(CANFrameTuple._fields)
