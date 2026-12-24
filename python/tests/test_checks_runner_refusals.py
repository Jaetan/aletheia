# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The check runner raises a kernel refusal as the kernel's message, verbatim, with its code.

The checks, the stream start and the stream end each answer the kernel's error
envelope; the runner adds nothing before its message.  The replies are canned
through :class:`aletheia.MockBackend` on the client the runner is handed, so no
kernel runs, and the log the runner streams holds one frame, or none.
"""

from __future__ import annotations

import json
import re
from typing import TYPE_CHECKING, Literal

import pytest
from _dbc_helpers import KernelReply

from aletheia import AletheiaClient, AletheiaError, ErrorCode, MockBackend
from aletheia._dbc_types import empty_dbc_tier2
from aletheia.checks_runner import run_checks

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.types import DBCDefinition, ErrorResponse

_REFUSAL: ErrorResponse = {
    "status": "error",
    "code": ErrorCode.HANDLER_NOT_STREAMING,
    "message": "kernel says no",
}
_SUCCESS = KernelReply(json.dumps({"status": "success"}).encode("utf-8"))
_ACK = KernelReply(json.dumps({"status": "ack"}).encode("utf-8"))
_DBC: DBCDefinition = {"version": "", "messages": [], **empty_dbc_tier2()}

# The runner's calls on the kernel, in the order it makes them, and the replies of
# the calls before each: the one frame of the log is sent after the stream starts.
Step = Literal["add_checks", "start_stream", "end_stream"]
_BEFORE: dict[Step, list[KernelReply]] = {
    "add_checks": [],
    "start_stream": [_SUCCESS],
    "end_stream": [_SUCCESS, _SUCCESS, _ACK],
}


@pytest.mark.parametrize("step", _BEFORE)
def test_a_refusal_is_the_kernels_message(tmp_path: Path, step: Step) -> None:
    """A refusal of *step* raises the kernel's message verbatim with its code."""
    log = tmp_path / "frames.log"
    log.write_text("(0.100000) can0 200#10\n", encoding="utf-8")
    replies = [*_BEFORE[step], json.dumps(_REFUSAL).encode("utf-8")]
    backend = MockBackend(replies)
    with AletheiaClient(backend=backend) as client, pytest.raises(AletheiaError) as excinfo:
        _ = run_checks(_DBC, [], str(log), client=client)
    assert str(excinfo.value) == "kernel says no", step
    assert excinfo.value.code == "handler_not_streaming", step


def test_a_log_of_no_frame_ends_no_stream(tmp_path: Path) -> None:
    """A log that gives no frame raises ValueError, and the stream is not ended.

    The stream's end would give a verdict on no frame; the mock has no reply
    queued for it, so a call to end the stream fails the test.
    """
    log = tmp_path / "empty.log"
    log.write_text("", encoding="utf-8")
    backend = MockBackend([_SUCCESS, _SUCCESS])
    refusal = f"the log {log} gives no frame to check"
    with (
        AletheiaClient(backend=backend) as client,
        pytest.raises(ValueError, match=f"^{re.escape(refusal)}$"),
    ):
        _ = run_checks(_DBC, [], str(log), client=client)
    assert backend.inputs == [
        b'{"type": "command", "command": "setProperties", "properties": []}',
        b"<binary:startStream>",
    ]
