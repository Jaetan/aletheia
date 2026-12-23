# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Child process for the streaming-residency regression test.

Runs in a *fresh* interpreter so ``resource.getrusage`` reports a peak that
belongs to this streaming session alone.  ``ru_maxrss`` is a process-wide
high-water mark: measured inside the pytest process it would already carry
whatever earlier tests allocated, and a genuine leak could hide under that
baseline.  A dedicated process removes the confound.

Invoked as ``python _residency_child.py <shape> <frames>``; prints one JSON
object on stdout describing the resident-set growth across the run.
"""

from __future__ import annotations

import json
import resource
import sys
from fractions import Fraction
from typing import TYPE_CHECKING, NewType, TypedDict

from _dbc_helpers import signal

from aletheia import AletheiaClient, Signal
from aletheia._dbc_types import empty_dbc_tier2
from aletheia.types import DLCByteCount, DLCCode

if TYPE_CHECKING:
    from aletheia.types import DBCDefinition, DBCSignal, JSONValue

# A session's shape, its number of frames, and a size in KiB.
ResidencyShape = NewType("ResidencyShape", str)
FrameCount = NewType("FrameCount", int)
Kibibytes = NewType("Kibibytes", int)

MESSAGE_ID = 256
DLC_BYTES = 8
EMPTY_MESSAGE = "empty-message"


class ResidencyReport(TypedDict):
    """What the child prints: the session it streamed and its resident set around it."""

    shape: ResidencyShape
    frames: FrameCount
    baseline_kib: Kibibytes
    peak_kib: Kibibytes
    growth_kib: Kibibytes


def read_report(document: JSONValue) -> ResidencyReport:
    """Return the report the child printed, refusing one of another shape whole."""
    match document:
        case {
            "shape": str() as shape,
            "frames": int() as frames,
            "baseline_kib": int() as baseline,
            "peak_kib": int() as peak,
            "growth_kib": int() as growth,
        }:
            return {
                "shape": ResidencyShape(shape),
                "frames": FrameCount(frames),
                "baseline_kib": Kibibytes(baseline),
                "peak_kib": Kibibytes(peak),
                "growth_kib": Kibibytes(growth),
            }
        case _:
            msg = f"not a residency report: {document}"
            raise ValueError(msg)


def peak_kib() -> Kibibytes:
    """Return this process's peak resident set size in KiB."""
    return Kibibytes(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


def _signal(name: str, start_bit: int) -> DBCSignal:
    """Build one 16-bit unsigned little-endian signal definition."""
    return signal(name, start_bit=start_bit, factor=Fraction(1, 10), maximum=6000)


def build_dbc(shape: str) -> DBCDefinition:
    """Build the DBC for a residency shape.

    ``empty-message`` carries no signals, so the cache stays empty and the run
    exercises the cache *value* the streaming step derives per frame.
    ``three-signals`` carries three, so the run additionally exercises the
    cache's entry spine.
    """
    signals: list[DBCSignal] = (
        []
        if shape == EMPTY_MESSAGE
        else [_signal("Speed", 0), _signal("RPM", 16), _signal("Temp", 32)]
    )
    return {
        "version": "1.0",
        "messages": [
            {
                "id": MESSAGE_ID,
                "name": "M",
                "dlc": DLCByteCount(DLC_BYTES),
                "sender": "ECU",
                "signals": signals,
            }
        ],
        **empty_dbc_tier2(),
    }


def main() -> int:
    """Stream ``frames`` frames and report the resident-set growth as JSON."""
    shape, frames = ResidencyShape(sys.argv[1]), FrameCount(int(sys.argv[2]))
    dbc = build_dbc(shape)

    with AletheiaClient() as client:
        # The kernel checks a property as it is built, so the client opens first.
        properties = (
            [] if shape == EMPTY_MESSAGE else [Signal("Speed").less_than(5000).always().to_dict()]
        )
        # Fail loud on setup errors: an error-path session would still run the
        # loop but measure nothing meaningful, giving false coverage for the
        # bounded-residency regression.
        parsed = client.parse_dbc(dbc)
        if parsed.get("status") != "success":
            msg = f"parse_dbc failed: {parsed}"
            raise RuntimeError(msg)
        props_resp = client.set_properties(properties)
        if props_resp.get("status") != "success":
            msg = f"set_properties failed: {props_resp}"
            raise RuntimeError(msg)
        client.start_stream()
        baseline = peak_kib()
        for i in range(frames):
            raw = (i * 7) % 60000
            payload = bytearray(DLC_BYTES)
            payload[0:2] = (raw & 0xFFFF).to_bytes(2, "little")
            payload[2:4] = ((raw * 3) & 0xFFFF).to_bytes(2, "little")
            payload[4:6] = ((raw // 7) & 0xFFFF).to_bytes(2, "little")
            client.send_frame(
                timestamp=(i + 1) * 1000, can_id=MESSAGE_ID, dlc=DLCCode(DLC_BYTES), data=payload
            )
        peak = peak_kib()
        client.end_stream()

    report: ResidencyReport = {
        "shape": shape,
        "frames": frames,
        "baseline_kib": baseline,
        "peak_kib": peak,
        "growth_kib": Kibibytes(peak - baseline),
    }
    json.dump(report, sys.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
