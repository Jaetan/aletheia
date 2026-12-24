# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The DBC texts, the checks file and the writers the CLI tests share.

One expected text is here too: two commands write the same one for one DBC.
"""

from __future__ import annotations

from pathlib import Path

import can
from _dbc_helpers import DBCText

_FIXTURES = Path(__file__).parent / "fixtures"
CORPUS_DIR = _FIXTURES / "dbc_corpus"

_DBC_HEADER = 'VERSION ""\n\n' + "NS_ :\n\n" + "BS_:\n\n" + "BU_:\n\n"

DBC_ENGINE_MSG = DBCText(
    "BO_ 256 EngineStatus: 8 ECU1\n"
    + ' SG_ EngineSpeed : 0|16@1+ (0.25,0) [0|8000] "rpm" Vector__XXX\n'
    + ' SG_ EngineTemp : 16|8@1+ (1,-40) [-40|215] "celsius" Vector__XXX\n'
)

DBC_BRAKE_MSG = DBCText(
    "BO_ 512 BrakeStatus: 8 ECU2\n"
    + ' SG_ BrakePressure : 0|16@1+ (0.1,0) [0|6553.5] "bar" Vector__XXX\n'
)

# What ``signals --json`` and ``format-dbc`` both print for a DBC holding the
# EngineStatus and BrakeStatus messages: the two commands write the same text.
ENGINE_AND_BRAKE_JSON = (_FIXTURES / "engine_and_brake.json").read_text(encoding="utf-8")

# Factor 1/8192 = 0.0001220703125 exactly: a terminating decimal with more
# significant figures than `{value:g}` keeps (six, "0.00012207"), so the signals
# listing renders it through the kernel's format_rational to print every digit.
# The maximum is the most the sixteen bits carry, 65535/8192.
DBC_FINE_MSG = DBCText(
    "BO_ 1024 FineMsg: 8 ECU4\n"
    + ' SG_ FineSignal : 0|16@1+ (0.0001220703125,0) [0|7.9998779296875] "x" Vector__XXX\n'
)

# A 16-byte CAN-FD message: a payload byte count of 16, DLC code 10.  The
# extract subcommand reads the byte count a DBC states, which for CAN-FD is
# no DLC code.
DBC_CANFD_MSG = DBCText(
    "BO_ 768 FDPayload: 16 ECU3\n"
    + ' SG_ FrontByte : 0|16@1+ (1,0) [0|65535] "raw" Vector__XXX\n'
    + ' SG_ BackByte  : 96|16@1+ (1,0) [0|65535] "raw" Vector__XXX\n'
)

CHECKS_YAML = (
    "checks:\n"
    + "  - name: Speed limit\n"
    + "    signal: EngineSpeed\n"
    + "    condition: never_exceeds\n"
    + "    value: 200\n"
    + "    severity: critical\n"
)


def write_dbc(path: Path, *messages: DBCText) -> None:
    """Write a minimal .dbc file from message blocks."""
    path.write_text(_DBC_HEADER + "\n".join(messages), encoding="utf-8")


def write_asc(path: Path, messages: list[can.Message]) -> None:
    """Write CAN messages to an ASC file."""
    writer = can.ASCWriter(str(path))
    for msg in messages:
        writer.on_message_received(msg)
    writer.stop()
