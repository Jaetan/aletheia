# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests of the CLI's ``format-dbc`` subcommand: the canonical JSON of a DBC, and its refusals."""

from __future__ import annotations

from typing import TYPE_CHECKING

import pytest
from _cli_inputs import DBC_BRAKE_MSG, DBC_ENGINE_MSG, ENGINE_AND_BRAKE_JSON, write_dbc

from aletheia.cli import main

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.common_types import Prose


class TestFormatDBCCommand:
    """Test 'aletheia format-dbc' -- DBC roundtrip through the Agda core."""

    @pytest.fixture
    def dbc_file(self, tmp_path: Path) -> Path:
        """Create a .dbc file with one message."""
        p = tmp_path / "format.dbc"
        write_dbc(p, DBC_ENGINE_MSG, DBC_BRAKE_MSG)
        return p

    def test_json_roundtrip(
        self,
        dbc_file: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """The canonical JSON mirrors the input DBC and is valid JSON."""
        code = main(["format-dbc", "--dbc", str(dbc_file)])
        assert code == 0
        assert capsys.readouterr().out == ENGINE_AND_BRAKE_JSON

    def test_missing_dbc_file(self, capsys: pytest.CaptureFixture[Prose]) -> None:
        """Non-existent --dbc argument fails fast with exit 2."""
        code = main(["format-dbc", "--dbc", "/nonexistent/file.dbc"])
        assert code == 2
        err = capsys.readouterr().err
        assert "not found" in err or "Error" in err

    def test_no_source_specified(self, capsys: pytest.CaptureFixture[Prose]) -> None:
        """Neither --dbc nor --excel: fail fast."""
        code = main(["format-dbc"])
        assert code == 2
        err = capsys.readouterr().err
        assert "DBC source" in err or "Error" in err
