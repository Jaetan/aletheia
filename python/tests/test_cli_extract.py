# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests of the CLI's ``extract`` subcommand.

They cover one frame's signals in text and JSON, and the subcommand's refusals.
"""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import pytest
from _cli_inputs import DBC_CANFD_MSG, DBC_ENGINE_MSG, write_dbc

from aletheia.cli import main

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.common_types import Prose
    from aletheia.types import JSONValue


class TestExtractCommand:
    """Test 'aletheia extract' -- requires FFI shared library."""

    @pytest.fixture
    def dbc_file(self, tmp_path: Path) -> Path:
        """Write a DBC fixture and return its path."""
        p = tmp_path / "test.dbc"
        write_dbc(p, DBC_ENGINE_MSG)
        return p

    def test_text_output(self, dbc_file: Path, capsys: pytest.CaptureFixture[Prose]) -> None:
        # EngineSpeed at bits 0:16 LE unsigned, factor=0.25, offset=0
        # Raw value 0x0320 = 800, physical = 800 * 0.25 = 200.0 rpm
        """Verify text output."""
        code = main(["extract", "--dbc", str(dbc_file), "0x100", "2003000000000000"])
        assert code == 0
        out = capsys.readouterr().out
        assert "EngineStatus" in out
        assert "EngineSpeed" in out
        assert "Errors: none" in out

    def test_json_output(self, dbc_file: Path, capsys: pytest.CaptureFixture[Prose]) -> None:
        """Verify json output."""
        code = main(["extract", "--dbc", str(dbc_file), "0x100", "2003000000000000", "--json"])
        assert code == 0
        expected: JSONValue = {
            "can_id": 256,
            "extended": False,
            "values": {"EngineSpeed": 200, "EngineTemp": -40},
            "errors": {},
            "absent": [],
        }
        assert capsys.readouterr().out == json.dumps(expected, indent=2) + "\n"

    def test_decimal_can_id(self, dbc_file: Path) -> None:
        """Verify decimal can id."""
        code = main(["extract", "--dbc", str(dbc_file), "256", "0000000000000000"])
        assert code == 0

    def test_space_separated_data(self, dbc_file: Path) -> None:
        """Verify space separated data."""
        code = main(["extract", "--dbc", str(dbc_file), "0x100", "20 03 00 00 00 00 00 00"])
        assert code == 0

    def test_wrong_data_length(self, dbc_file: Path) -> None:
        """Verify wrong data length."""
        code = main(["extract", "--dbc", str(dbc_file), "0x100", "AABB"])
        assert code == 2

    def test_missing_dbc(self) -> None:
        """Verify missing dbc."""
        code = main(["extract", "--dbc", "/nonexistent.dbc", "0x100", "0000000000000000"])
        assert code == 2

    def test_canfd_16_byte_payload(
        self,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """A 16-byte CAN-FD payload extracts both its signals.

        The DBC states the payload byte count, 16, which is no DLC code: the
        payload's length is checked against that count, and the kernel is
        handed the DLC code ``bytes_to_dlc`` makes of it.
        """
        p = tmp_path / "canfd.dbc"
        write_dbc(p, DBC_CANFD_MSG)
        # 16-byte payload: FrontByte = 0x0102 (bits 0:16), BackByte = 0xABCD
        # (bits 96:112).  Little-endian raw: 02 01 .. .. .. .. .. .. .. .. ..
        # .. CD AB .. ..
        payload = "0201" + "00" * 10 + "CDAB" + "0000"
        code = main(["extract", "--dbc", str(p), "768", payload, "--json"])
        assert code == 0
        expected: JSONValue = {
            "can_id": 768,
            "extended": False,
            "values": {"FrontByte": 258, "BackByte": 43981},
            "errors": {},
            "absent": [],
        }
        assert capsys.readouterr().out == json.dumps(expected, indent=2) + "\n"
