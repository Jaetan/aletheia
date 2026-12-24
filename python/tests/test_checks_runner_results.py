# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The check runner reports each result the kernel gives, every field as the kernel wrote it.

A frame's fails result is a violation at the frame's time; a stream end's fails
result is a violation, and its unresolved result an unresolved entry, at time
0.  A check is named by its name, or by its place where it has none.  Where the
client attached its enrichment, the reason, the first signal and the condition
come from it; where not, the reason is the kernel's and no signal is named.
Most tests hand the runner a client whose frame and stream-end answers are plain
dicts, so no kernel answers the stream; each compares the whole result.  The
last ones let the runner open its own client over the kernel.
"""

from __future__ import annotations

from enum import IntEnum
from fractions import Fraction
from typing import TYPE_CHECKING, Literal
from unittest.mock import Mock, call

import pytest
from _cli_check_helpers import dbc_text
from _stream_helpers import run_checks_over_one_frame

from aletheia import AletheiaClient, AletheiaError, BatchError, MockBackend, ProtocolError
from aletheia._dbc_types import empty_dbc_tier2
from aletheia.checks import signal
from aletheia.checks_runner import CheckRunResult, run_checks
from aletheia.codes import ErrorCode
from aletheia.dbc import dbc_to_json
from aletheia.types import DLCCode

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia import FrameResponse
    from aletheia.checks import CheckResult
    from aletheia.types import (
        AckResponse,
        CompleteResponse,
        DBCDefinition,
        ErrorResponse,
        PropertyResultEntry,
        ViolationEnrichment,
    )

# Building the checks renders their thresholds through the kernel renderer,
# which needs a live GHC runtime.
pytestmark = pytest.mark.usefixtures("rts_up")


class _Check(IntEnum):
    """The place of each check :func:`_checks` gives."""

    SPEED_LIMIT = 0
    UNNAMED = 1


def _checks() -> list[CheckResult]:
    """Two checks: the first named, with a severity; the second with neither."""
    return [
        signal("Speed").never_exceeds(220).named("Speed limit").severity("safety"),
        signal("Rpm").never_exceeds(9000),
    ]


_ACK: AckResponse = {"status": "ack"}
_HOLDS: PropertyResultEntry = {"type": "property", "status": "holds", "property_index": 0}
_NOTHING_AT_THE_END: CompleteResponse = {"status": "complete", "results": [], "warnings": []}
_ENRICHED_REASON = "Speed = 441/2 (formula: always(Speed <= 220))"
_ENRICHMENT: ViolationEnrichment = {
    "signals": {"Speed": Fraction(441, 2), "Rpm": Fraction(9001)},
    "formula_desc": "always(Speed <= 220)",
    "enriched_reason": _ENRICHED_REASON,
    "core_reason": "kernel reason",
}


def _result(
    status: Literal["fails", "unresolved"],
    check: _Check,
    *,
    enriched: bool,
    at: Literal[0, 7, 100] = 0,
) -> PropertyResultEntry:
    """Build a *status* result of *check* at time *at*, enriched when *enriched*."""
    entry: PropertyResultEntry = {
        "type": "property",
        "status": status,
        "property_index": check,
        "timestamp": at,
        "reason": "kernel reason",
    }
    if enriched:
        entry["enrichment"] = _ENRICHMENT
    return entry


def _at_the_end(*results: PropertyResultEntry) -> CompleteResponse:
    """Build a stream end giving *results*."""
    return {"status": "complete", "results": list(results), "warnings": []}


def test_a_frames_enriched_fails_result(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The violation names the check, the frame's time, the enrichment's reason and first signal."""
    frame = _result("fails", _Check.SPEED_LIMIT, enriched=True, at=100)
    result = run_checks_over_one_frame(tmp_path, monkeypatch, _checks(), frame, _NOTHING_AT_THE_END)
    assert result == CheckRunResult(
        violations=[
            {
                "check_index": 0,
                "check_name": "Speed limit",
                "severity": "safety",
                "timestamp_us": 100,
                "reason": _ENRICHED_REASON,
                "signal_name": "Speed",
                "actual_value": Fraction(441, 2),
                "condition": "always(Speed <= 220)",
            }
        ],
        unresolved=[],
        total_frames=1,
    )


def test_a_frames_bare_fails_result(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Without enrichment the reason is the kernel's, and no signal or condition is named."""
    frame = _result("fails", _Check.UNNAMED, enriched=False, at=100)
    result = run_checks_over_one_frame(tmp_path, monkeypatch, _checks(), frame, _NOTHING_AT_THE_END)
    assert result == CheckRunResult(
        violations=[
            {
                "check_index": 1,
                "check_name": "Check #1",
                "severity": "",
                "timestamp_us": 100,
                "reason": "kernel reason",
                "signal_name": "",
                "actual_value": None,
                "condition": "",
            }
        ],
        unresolved=[],
        total_frames=1,
    )


def test_the_stream_ends_enriched_results(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """At the end, a fails and an unresolved result take the enrichment's reason, at time 0."""
    end = _at_the_end(
        _result("fails", _Check.SPEED_LIMIT, enriched=True, at=7),
        _result("unresolved", _Check.UNNAMED, enriched=True),
    )
    result = run_checks_over_one_frame(tmp_path, monkeypatch, _checks(), _HOLDS, end)
    assert result == CheckRunResult(
        violations=[
            {
                "check_index": 0,
                "check_name": "Speed limit",
                "severity": "safety",
                "timestamp_us": 0,
                "reason": _ENRICHED_REASON,
                "signal_name": "",
                "actual_value": None,
                "condition": "always(Speed <= 220)",
            }
        ],
        unresolved=[
            {
                "check_index": 1,
                "check_name": "Check #1",
                "severity": "",
                "timestamp_us": 0,
                "reason": _ENRICHED_REASON,
                "signal_name": "",
                "actual_value": None,
                "condition": "always(Speed <= 220)",
            }
        ],
        total_frames=1,
    )


def test_the_stream_ends_bare_results(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Without enrichment, an end result's reason is the kernel's and no condition is named."""
    end = _at_the_end(
        _result("unresolved", _Check.SPEED_LIMIT, enriched=False),
        _result("fails", _Check.UNNAMED, enriched=False),
    )
    result = run_checks_over_one_frame(tmp_path, monkeypatch, _checks(), _HOLDS, end)
    assert result == CheckRunResult(
        violations=[
            {
                "check_index": 1,
                "check_name": "Check #1",
                "severity": "",
                "timestamp_us": 0,
                "reason": "kernel reason",
                "signal_name": "",
                "actual_value": None,
                "condition": "",
            }
        ],
        unresolved=[
            {
                "check_index": 0,
                "check_name": "Speed limit",
                "severity": "safety",
                "timestamp_us": 0,
                "reason": "kernel reason",
                "signal_name": "",
                "actual_value": None,
                "condition": "",
            }
        ],
        total_frames=1,
    )


# A CAN 2.0 frame, then a CAN-FD frame with an extended ID and both of its flags set.
_TWO_FRAMES = "(0.100000) can0 100#11\n(0.200000) can0 12345678##3AABB\n"
_EMPTY_DBC: DBCDefinition = {"version": "", "messages": [], **empty_dbc_tier2()}


def _over_two_frames(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, replies: list[FrameResponse]
) -> tuple[CheckRunResult, Mock]:
    """Run the checks over :data:`_TWO_FRAMES`, its frames answered *replies* in turn.

    The stand-in that took the frames comes back with the result.
    """
    log = tmp_path / "frames.log"
    _ = log.write_text(_TWO_FRAMES, encoding="utf-8")
    send_frame = Mock(side_effect=replies)
    success = b'{"status": "success"}'
    with AletheiaClient(backend=MockBackend([success, success])) as client:
        monkeypatch.setattr(client, "send_frame", send_frame)
        monkeypatch.setattr(client, "end_stream", Mock(return_value=_NOTHING_AT_THE_END))
        result = run_checks(_EMPTY_DBC, _checks(), str(log), client=client)
    return result, send_frame


def test_every_frame_is_counted_and_sent_as_read(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Each frame reaches the client with its ID's width and its CAN-FD flags, and is counted."""
    result, send_frame = _over_two_frames(tmp_path, monkeypatch, [_ACK, _ACK])
    assert result == CheckRunResult(violations=[], unresolved=[], total_frames=2)
    assert send_frame.call_args_list == [
        call(100_000, 0x100, DLCCode(1), bytearray(b"\x11"), extended=False, brs=None, esi=None),
        call(
            200_000,
            0x12345678,
            DLCCode(2),
            bytearray(b"\xaa\xbb"),
            extended=True,
            brs=True,
            esi=True,
        ),
    ]


def test_a_refused_frame_is_named_by_its_place(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The kernel's refusal of the second frame raises BatchError at frame 1, with no results."""
    refusal: ErrorResponse = {
        "status": "error",
        "code": ErrorCode.HANDLER_NON_MONOTONIC_TIMESTAMP,
        "message": "kernel refusal",
    }
    with pytest.raises(BatchError) as refused:
        _ = _over_two_frames(tmp_path, monkeypatch, [_ACK, refusal])
    error = refused.value
    assert (str(error), error.frame_index, error.partial_results) == (
        "frame 1: kernel refusal",
        1,
        [],
    )
    assert isinstance(error.cause, ProtocolError)
    assert (str(error.cause), error.cause.code) == (
        "kernel refusal",
        ErrorCode.HANDLER_NON_MONOTONIC_TIMESTAMP,
    )


def _vehicle(folder: Path) -> DBCDefinition:
    """Build a DBC of one message, ID 0x200, whose first byte is the speed."""
    path = folder / "vehicle.dbc"
    _ = path.write_text(
        dbc_text(512, "Vehicle", 'Speed : 0|8@1+ (1,0) [0|255] "kph"'), encoding="utf-8"
    )
    return dbc_to_json(path)


def test_a_client_of_its_own_streams_the_default_checks(tmp_path: Path) -> None:
    """With no client given, the runner opens one holding the default checks, as a caller would."""
    log = tmp_path / "drive.log"
    _ = log.write_text("(0.100000) can0 200#C8\n", encoding="utf-8")
    dbc = _vehicle(tmp_path)
    default = [signal("Speed").never_exceeds(100).named("Speed limit")]
    own = run_checks(dbc, [], str(log), default)
    with AletheiaClient(default_checks=default) as client:
        _ = client.parse_dbc(dbc)
        given = run_checks(dbc, [], str(log), default, client=client)
    assert own == given
    assert [violation["check_name"] for violation in own.violations] == ["Speed limit"]


def test_a_dbc_the_kernel_refuses_raises_its_words(tmp_path: Path) -> None:
    """With no client given, a DBC the kernel refuses raises its message and its code."""
    log = tmp_path / "drive.log"
    _ = log.write_text("(0.100000) can0 200#C8\n", encoding="utf-8")
    dbc = _vehicle(tmp_path)
    # The message holds 8 bytes: an 8-bit signal from bit 60 ends past them.
    dbc["messages"][0]["signals"][0]["startBit"] = 60
    with AletheiaClient() as client:
        reply = client.parse_dbc(dbc)
    assert reply["status"] == "error"
    with pytest.raises(AletheiaError) as refused:
        _ = run_checks(dbc, [], str(log))
    assert (str(refused.value), refused.value.code) == (reply["message"], reply["code"])
