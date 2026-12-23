# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests of the CLI's ``mux-query`` subcommand.

They cover a message's multiplex structure, read through the kernel, in text and
JSON, and the subcommand's refusals.
"""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import pytest
from _cli_inputs import DBC_ENGINE_MSG, write_dbc
from _dbc_helpers import DBCText

from aletheia.cli import main

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.common_types import Prose
    from aletheia.types import JSONValue

_DBC_MUX_MSG = DBCText(
    "BO_ 768 DiagStatus: 8 ECU1\n"
    + ' SG_ Mode M : 0|8@1+ (1,0) [0|255] "" Vector__XXX\n'
    + ' SG_ Always1 : 56|8@1+ (1,0) [0|255] "" Vector__XXX\n'
    + ' SG_ RpmMux m0 : 8|16@1+ (1,0) [0|65535] "rpm" Vector__XXX\n'
    + ' SG_ TempMux m1 : 8|16@1+ (1,-40) [-40|215] "celsius" Vector__XXX\n'
)


class TestMuxQueryCommand:
    """Test 'aletheia mux-query': a message's multiplex structure, read through the kernel."""

    @pytest.fixture
    def dbc_file(self, tmp_path: Path) -> Path:
        """Create a .dbc file with one multiplexed and one plain message."""
        p = tmp_path / "mux.dbc"
        write_dbc(p, DBC_ENGINE_MSG, _DBC_MUX_MSG)
        return p

    def test_summary_text_plain_message(
        self,
        dbc_file: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """Verify summary text plain message."""
        code = main(["mux-query", "--dbc", str(dbc_file), "0x100"])
        assert code == 0
        out = capsys.readouterr().out
        assert "EngineStatus" in out
        assert "Not multiplexed" in out

    def test_summary_text_multiplexed(
        self,
        dbc_file: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """Verify summary text multiplexed."""
        code = main(["mux-query", "--dbc", str(dbc_file), "0x300"])
        assert code == 0
        out = capsys.readouterr().out
        assert "DiagStatus" in out
        assert "Multiplexors: Mode" in out
        assert "value 0" in out
        assert "RpmMux" in out
        assert "value 1" in out
        assert "TempMux" in out

    def test_summary_json(
        self,
        dbc_file: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """Verify summary json."""
        code = main(["mux-query", "--dbc", str(dbc_file), "0x300", "--json"])
        assert code == 0
        expected: JSONValue = {
            "message_id": 768,
            "message_name": "DiagStatus",
            "is_multiplexed": True,
            "multiplexors": [
                {
                    "name": "Mode",
                    "values": [
                        {"value": 0, "signals": ["Mode", "Always1", "RpmMux"]},
                        {"value": 1, "signals": ["Mode", "Always1", "TempMux"]},
                    ],
                }
            ],
        }
        assert capsys.readouterr().out == json.dumps(expected, indent=2) + "\n"

    def test_selection_by_mux_and_value_text(
        self,
        dbc_file: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """Verify selection by mux and value text."""
        code = main(
            [
                "mux-query",
                "--dbc",
                str(dbc_file),
                "0x300",
                "--mux",
                "Mode",
                "--value",
                "0",
            ]
        )
        assert code == 0
        out = capsys.readouterr().out
        assert "Mode = 0" in out
        assert "RpmMux" in out
        assert "Always1" in out
        assert "TempMux" not in out

    def test_selection_by_mux_and_value_json(
        self,
        dbc_file: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """Verify selection by mux and value json."""
        code = main(
            [
                "mux-query",
                "--dbc",
                str(dbc_file),
                "0x300",
                "--mux",
                "Mode",
                "--value",
                "1",
                "--json",
            ]
        )
        assert code == 0
        expected: JSONValue = {
            "message_id": 768,
            "message_name": "DiagStatus",
            "multiplexor": "Mode",
            "value": 1,
            "signals": ["Mode", "Always1", "TempMux"],
        }
        assert capsys.readouterr().out == json.dumps(expected, indent=2) + "\n"

    def test_message_by_name(
        self,
        dbc_file: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """Verify message by name."""
        code = main(["mux-query", "--dbc", str(dbc_file), "DiagStatus"])
        assert code == 0
        out = capsys.readouterr().out
        assert "DiagStatus" in out
        assert "Multiplexors: Mode" in out

    def test_unknown_message(self, dbc_file: Path) -> None:
        """Verify unknown message."""
        code = main(["mux-query", "--dbc", str(dbc_file), "0x999"])
        assert code == 2

    def test_unknown_message_name(self, dbc_file: Path) -> None:
        """Verify unknown message name."""
        code = main(["mux-query", "--dbc", str(dbc_file), "NoSuchMessage"])
        assert code == 2

    def test_unknown_multiplexor(self, dbc_file: Path) -> None:
        """Verify unknown multiplexor."""
        code = main(
            [
                "mux-query",
                "--dbc",
                str(dbc_file),
                "0x300",
                "--mux",
                "NoSuch",
                "--value",
                "0",
            ]
        )
        assert code == 2

    def test_mux_without_value_rejected(self, dbc_file: Path) -> None:
        """Verify mux without value rejected."""
        code = main(
            [
                "mux-query",
                "--dbc",
                str(dbc_file),
                "0x300",
                "--mux",
                "Mode",
            ]
        )
        assert code == 2

    def test_value_without_mux_rejected(self, dbc_file: Path) -> None:
        """Verify value without mux rejected."""
        code = main(
            [
                "mux-query",
                "--dbc",
                str(dbc_file),
                "0x300",
                "--value",
                "0",
            ]
        )
        assert code == 2
