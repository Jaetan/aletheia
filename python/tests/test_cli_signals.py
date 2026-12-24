# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests of the CLI's ``signals`` subcommand: its text and JSON listings and its refusals."""

from __future__ import annotations

import os
from typing import TYPE_CHECKING

import pytest
from _cli_inputs import (
    DBC_BRAKE_MSG,
    DBC_ENGINE_MSG,
    DBC_FINE_MSG,
    ENGINE_AND_BRAKE_JSON,
    write_dbc,
)

from aletheia.cli import main

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.common_types import Prose


class TestSignalsCommand:
    """Test 'aletheia signals' -- pure DBC traversal, no FFI needed."""

    @pytest.fixture
    def dbc_file(self, tmp_path: Path) -> Path:
        """Create a .dbc file with two messages."""
        p = tmp_path / "test.dbc"
        write_dbc(p, DBC_ENGINE_MSG, DBC_BRAKE_MSG)
        return p

    def test_text_output(self, dbc_file: Path, capsys: pytest.CaptureFixture[Prose]) -> None:
        """Verify text output."""
        code = main(["signals", "--dbc", str(dbc_file)])
        assert code == 0
        out = capsys.readouterr().out
        assert "EngineStatus" in out
        assert "EngineSpeed" in out
        assert "BrakePressure" in out
        assert "2 messages, 3 signals" in out

    def test_text_renders_factor_exactly(
        self, tmp_path: Path, capsys: pytest.CaptureFixture[Prose]
    ) -> None:
        """A fine-resolution factor renders exactly via the kernel format_rational.

        The exact render contains the full-precision string of 1/8192, which
        the six-figure form ``0.00012207`` does not.
        """
        p = tmp_path / "fine.dbc"
        write_dbc(p, DBC_FINE_MSG)
        code = main(["signals", "--dbc", str(p)])
        assert code == 0
        out = capsys.readouterr().out
        assert "x0.0001220703125" in out

    def test_json_output(self, dbc_file: Path, capsys: pytest.CaptureFixture[Prose]) -> None:
        """Verify json output."""
        code = main(["signals", "--dbc", str(dbc_file), "--json"])
        assert code == 0
        assert capsys.readouterr().out == ENGINE_AND_BRAKE_JSON

    def test_missing_dbc_file(self) -> None:
        """Verify missing dbc file."""
        code = main(["signals", "--dbc", "/nonexistent/file.dbc"])
        assert code == 2

    @pytest.mark.skipif(os.geteuid() == 0, reason="root reads through a mode of 000")
    def test_unreadable_dbc_file(
        self, dbc_file: Path, capsys: pytest.CaptureFixture[Prose]
    ) -> None:
        """A .dbc the user may not read exits 2 with one error line, never a traceback."""
        dbc_file.chmod(0)
        try:
            assert main(["signals", "--dbc", str(dbc_file)]) == 2
            assert "Permission denied" in capsys.readouterr().err
        finally:
            dbc_file.chmod(0o600)

    def test_no_dbc_specified(self) -> None:
        """Verify no dbc specified."""
        code = main(["signals"])
        assert code == 2
