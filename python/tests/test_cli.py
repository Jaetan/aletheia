# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Unit tests for the CLI module's argument helpers and its argument refusals.

Tests cover the hex data, CAN ID and timestamp helpers, and the exit codes of a
missing or unknown subcommand and of a check with no DBC. Each subcommand's own
tests are in ``test_cli_<subcommand>.py``, and a report stdout refuses is
``test_cli_unwritable_report.py``'s.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

import pytest
from _cli_inputs import CHECKS_YAML

from aletheia import ValidationError
from aletheia.cli import format_timestamp, main, parse_can_id, parse_hex_data

if TYPE_CHECKING:
    from pathlib import Path


class TestParseHexData:
    """Test parse_hex_data: various hex formats -> bytearray."""

    def test_contiguous_hex(self) -> None:
        """Verify contiguous hex."""
        result = parse_hex_data("401F7D0000000000")
        assert result == bytearray([0x40, 0x1F, 0x7D, 0x00, 0x00, 0x00, 0x00, 0x00])

    def test_space_separated(self) -> None:
        """Verify space separated."""
        result = parse_hex_data("40 1F 7D 00 00 00 00 00")
        assert result == bytearray([0x40, 0x1F, 0x7D, 0x00, 0x00, 0x00, 0x00, 0x00])

    def test_colon_separated(self) -> None:
        """Verify colon separated."""
        result = parse_hex_data("40:1F:7D:00:00:00:00:00")
        assert result == bytearray([0x40, 0x1F, 0x7D, 0x00, 0x00, 0x00, 0x00, 0x00])

    def test_with_0x_prefix(self) -> None:
        """Verify with 0x prefix."""
        result = parse_hex_data("0x401F7D0000000000")
        assert result == bytearray([0x40, 0x1F, 0x7D, 0x00, 0x00, 0x00, 0x00, 0x00])

    def test_lowercase(self) -> None:
        """Verify lowercase."""
        result = parse_hex_data("deadbeef")
        assert result == bytearray([0xDE, 0xAD, 0xBE, 0xEF])

    def test_empty_string(self) -> None:
        """Verify empty string."""
        result = parse_hex_data("")
        assert result == bytearray()

    def test_odd_length_raises(self) -> None:
        """Verify odd length raises."""
        with pytest.raises(ValidationError, match="odd number"):
            parse_hex_data("ABC")

    def test_invalid_hex_raises(self) -> None:
        """Verify invalid hex raises."""
        with pytest.raises(ValidationError, match="Invalid hex data"):
            parse_hex_data("ZZZZ")


class TestParseCanId:
    """Test parse_can_id: hex/decimal parsing, error cases."""

    def test_hex_id(self) -> None:
        """Verify hex id."""
        assert parse_can_id("0x100") == 256

    def test_hex_uppercase(self) -> None:
        """Verify hex uppercase."""
        assert parse_can_id("0X1FF") == 511

    def test_decimal_id(self) -> None:
        """Verify decimal id."""
        assert parse_can_id("256") == 256

    def test_zero(self) -> None:
        """Verify zero."""
        assert parse_can_id("0") == 0

    def test_whitespace_stripped(self) -> None:
        """Verify whitespace stripped."""
        assert parse_can_id("  0x100  ") == 256

    def test_invalid_raises(self) -> None:
        """Verify invalid raises."""
        with pytest.raises(ValidationError, match="Invalid CAN ID"):
            parse_can_id("not_a_number")


class TestFormatTimestamp:
    """Test format_timestamp: microseconds -> human-readable string."""

    def test_zero(self) -> None:
        """Verify zero."""
        assert format_timestamp(0) == "0.000ms"

    def test_milliseconds(self) -> None:
        """Verify milliseconds."""
        assert format_timestamp(1234500) == "1234.500ms"

    def test_exact_ms(self) -> None:
        """Verify exact ms."""
        assert format_timestamp(1000) == "1.000ms"

    def test_sub_millisecond(self) -> None:
        """Verify sub millisecond."""
        assert format_timestamp(500) == "0.500ms"


class TestErrorCases:
    """Test error handling and exit codes."""

    def test_no_subcommand(self) -> None:
        """Verify no subcommand."""
        code = main([])
        assert code == 2

    def test_unknown_subcommand(self) -> None:
        """Verify unknown subcommand."""
        code = main(["unknown"])
        assert code == 2

    def test_check_missing_dbc(self, tmp_path: Path) -> None:
        """Verify check missing dbc."""
        asc = tmp_path / "test.asc"
        asc.touch()
        checks = tmp_path / "checks.yaml"
        checks.write_text(CHECKS_YAML, encoding="utf-8")
        code = main(["check", "--checks", str(checks), str(asc)])
        assert code == 2
