# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""``aletheia check`` stops at a line of the log it cannot read.

A frame left out of the run could hold the reading that fails a check, and the
run would then report "all checks passed".  So the check runner reads the log
strictly: a line the log library cannot read, or a text log whose last line has
no line end, ends the run with the reader's words and exit code 2, and so does
a compressed log cut short, or a BLF log the log library cannot read.

Fixtures are generated in ``tmp_path``.  See ``_cli_check_helpers`` for the
shared scaffolding.
"""

from __future__ import annotations

import gzip
from enum import StrEnum
from typing import TYPE_CHECKING

import can
import pytest
from _cli_check_helpers import (
    CheckInputs,
    dbc_text,
    never_exceeds_yaml,
    report,
    run_check,
    skip_without_ffi,
)

if TYPE_CHECKING:
    from pathlib import Path

_SIGNAL = 'Speed : 0|8@1+ (1,0) [0|255] "kph"'


class _Log(StrEnum):
    """A log the run reads, written under the file name its member's name spells."""

    # Three frames whose second one declares two bytes and holds one: the log
    # library cannot read it, and its 0xFF would break the 100 kph limit.
    DAMAGED_ASC = """\
date Sat Dec 20 10:00:00.000 2026
base hex  timestamps absolute
internal events logged
   0.100000 1  200             Rx   d 1 10
   0.200000 1  200             Rx   d 2 FF
   0.300000 1  200             Rx   d 1 20
"""
    # Two frames, the second one cut in its byte and without its line end.
    CUT_LOG = "(0.100000) can0 200#10\n(0.200000) can0 200#F"
    # Two whole frames, compressed and then cut by the tests that need it.
    SOUND_LOG = "(0.100000) can0 200#10\n(0.200000) can0 200#20\n"
    # A whole log that holds no frame.
    EMPTY_LOG = ""

    def inputs(self, folder: Path) -> CheckInputs:
        """Write the log, a one-signal DBC and a speed limit; return the command's inputs."""
        dbc = folder / "vehicle.dbc"
        dbc.write_text(dbc_text(512, "Vehicle", _SIGNAL), encoding="utf-8")
        checks = folder / "checks.yaml"
        checks.write_text(
            never_exceeds_yaml("Speed limit", "Speed", "100", "safety"), encoding="utf-8"
        )
        log = folder / self.name.lower().replace("_", ".")
        log.write_text(self, encoding="utf-8")
        return CheckInputs(log=log, dbc=dbc, checks=checks)


def test_a_damaged_line_ends_the_run(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The run ends at the damaged line, in the log library's words, with exit code 2."""
    skip_without_ffi()
    result = run_check(_Log.DAMAGED_ASC.inputs(tmp_path), monkeypatch)
    assert (result.returncode, result.stdout, result.stderr) == (
        2,
        "",
        "Error: a frame the log library cannot read: Skipping malformed ASC frame: "
        + "0.200000 1  200             Rx   d 2 FF (Expected 2 data bytes, but only found 1)\n",
    ), report(result)


def test_a_cut_last_line_ends_the_run(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A text log without its last line end is refused before any frame, with exit code 2."""
    skip_without_ffi()
    inputs = _Log.CUT_LOG.inputs(tmp_path)
    result = run_check(inputs, monkeypatch)
    assert (result.returncode, result.stdout, result.stderr) == (
        2,
        "",
        f"Error: the last line of {inputs.log} has no line end: the log may be cut short. "
        + "If the log is whole, end its last line with a line end.\n",
    ), report(result)


def test_a_cut_compressed_log_ends_the_run(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A compressed log cut in its compressed bytes ends the run with exit code 2."""
    skip_without_ffi()
    inputs = _Log.SOUND_LOG.inputs(tmp_path)
    log = inputs.log.with_name(inputs.log.name + ".gz")
    _ = log.write_bytes(gzip.compress(inputs.log.read_bytes())[:-6])
    result = run_check(inputs._replace(log=log), monkeypatch)
    assert (result.returncode, result.stdout, result.stderr) == (
        2,
        "",
        f"Error: the compressed log {log} ends before its end marker: the log may be cut short\n",
    ), report(result)


def test_a_damaged_blf_log_ends_the_run(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A BLF log whose container the log library cannot decompress ends the run with exit code 2.

    The file header is 144 bytes, and a container's compressed data starts 32
    bytes into the container's object.
    """
    skip_without_ffi()
    inputs = _Log.SOUND_LOG.inputs(tmp_path)
    log = tmp_path / "damaged.blf"
    with can.Logger(log) as writer:
        writer.on_message_received(
            can.Message(
                timestamp=0.1, arbitration_id=0x200, data=bytes([0x10]), is_extended_id=False
            )
        )
    raw = bytearray(log.read_bytes())
    raw[raw.index(b"LOBJ", 144) + 32] ^= 0xFF
    _ = log.write_bytes(raw)
    result = run_check(inputs._replace(log=log), monkeypatch)
    assert (result.returncode, result.stdout, result.stderr) == (
        2,
        "",
        f"Error: the log library cannot read {log}: "
        + "Error -3 while decompressing data: incorrect header check\n",
    ), report(result)


@pytest.mark.parametrize("as_json", [False, True])
def test_a_log_of_no_frame_ends_the_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *, as_json: bool
) -> None:
    """A log that gives no frame gives no verdict: the run ends with exit code 2, in both forms."""
    skip_without_ffi()
    inputs = _Log.EMPTY_LOG.inputs(tmp_path)._replace(as_json=as_json)
    result = run_check(inputs, monkeypatch)
    assert (result.returncode, result.stdout, result.stderr) == (
        2,
        "",
        f"Error: the log {inputs.log} gives no frame to check\n",
    ), report(result)


def test_a_blf_log_with_an_object_of_another_type_ends_the_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A BLF log whose one container became an object of another type ends the run, exit code 2.

    The log library skips such an object without a word; the file header is 144
    bytes, and an object's type is at bytes 12 to 15 of the object.
    """
    skip_without_ffi()
    inputs = _Log.SOUND_LOG.inputs(tmp_path)
    log = tmp_path / "damaged.blf"
    with can.Logger(log) as writer:
        writer.on_message_received(
            can.Message(
                timestamp=0.1, arbitration_id=0x200, data=bytes([0x10]), is_extended_id=False
            )
        )
    raw = bytearray(log.read_bytes())
    raw[144 + 12] ^= 0xFF
    _ = log.write_bytes(raw)
    result = run_check(inputs._replace(log=log), monkeypatch)
    assert (result.returncode, result.stdout, result.stderr) == (
        2,
        "",
        f"Error: the objects of {log} break at byte 144: the log may be damaged\n",
    ), report(result)
