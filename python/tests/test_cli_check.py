# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests of the CLI's ``check`` subcommand.

They cover a log run against a checks file, the reports of that run and the
subcommand's refusals.
"""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import can
import pytest
from _cli_inputs import CHECKS_YAML, DBC_ENGINE_MSG, write_asc, write_dbc

from aletheia import AletheiaClient
from aletheia._dbc_types import empty_dbc_tier2
from aletheia.cli import main
from aletheia.dbc import dbc_to_json
from aletheia.testing import run_checks

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.common_types import Prose
    from aletheia.types import DBCDefinition, JSONValue


class TestCheckCommand:
    """Test 'aletheia check' -- requires FFI shared library."""

    @pytest.fixture
    def dbc_file(self, tmp_path: Path) -> Path:
        """Write a DBC fixture and return its path."""
        p = tmp_path / "test.dbc"
        write_dbc(p, DBC_ENGINE_MSG)
        return p

    @pytest.fixture
    def checks_file(self, tmp_path: Path) -> Path:
        """Write a checks YAML fixture and return its path."""
        p = tmp_path / "checks.yaml"
        p.write_text(CHECKS_YAML, encoding="utf-8")
        return p

    def test_passing_log(
        self,
        dbc_file: Path,
        checks_file: Path,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """All checks pass -- exit code 0."""
        asc_file = tmp_path / "pass.asc"
        # EngineSpeed raw = 400 -> physical = 400 * 0.25 = 100.0 rpm (< 200)
        write_asc(
            asc_file,
            [
                can.Message(
                    timestamp=1.0,
                    arbitration_id=0x100,
                    data=bytearray([0x90, 0x01, 0, 0, 0, 0, 0, 0]),
                    is_extended_id=False,
                ),
            ],
        )

        code = main(
            [
                "check",
                "--dbc",
                str(dbc_file),
                "--checks",
                str(checks_file),
                str(asc_file),
            ]
        )
        assert code == 0
        out = capsys.readouterr().out
        assert "all checks passed" in out

    def test_passing_log_json(
        self,
        dbc_file: Path,
        checks_file: Path,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """JSON output when all checks pass."""
        asc_file = tmp_path / "pass.asc"
        write_asc(
            asc_file,
            [
                can.Message(
                    timestamp=1.0,
                    arbitration_id=0x100,
                    data=bytearray([0x90, 0x01, 0, 0, 0, 0, 0, 0]),
                    is_extended_id=False,
                ),
            ],
        )

        code = main(
            [
                "check",
                "--dbc",
                str(dbc_file),
                "--checks",
                str(checks_file),
                "--json",
                str(asc_file),
            ]
        )
        assert code == 0
        expected: JSONValue = {
            "status": "pass",
            "total_frames": 1,
            "total_violations": 0,
            "total_unresolved": 0,
            "violations": [],
            "unresolved": [],
        }
        assert capsys.readouterr().out == json.dumps(expected, indent=2) + "\n"

    def test_violation_detected(
        self,
        dbc_file: Path,
        checks_file: Path,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """Violation detected -- exit code 1, enriched reason in text output."""
        asc_file = tmp_path / "fail.asc"
        # EngineSpeed raw = 4000 -> physical = 4000 * 0.25 = 1000.0 rpm (> 200)
        write_asc(
            asc_file,
            [
                can.Message(
                    timestamp=1.0,
                    arbitration_id=0x100,
                    data=bytearray([0xA0, 0x0F, 0, 0, 0, 0, 0, 0]),
                    is_extended_id=False,
                ),
            ],
        )

        code = main(
            [
                "check",
                "--dbc",
                str(dbc_file),
                "--checks",
                str(checks_file),
                str(asc_file),
            ]
        )
        assert code == 1
        out = capsys.readouterr().out
        assert "violation" in out.lower()
        assert "EngineSpeed" in out
        assert "1000" in out

    def test_violation_json(
        self,
        dbc_file: Path,
        checks_file: Path,
        tmp_path: Path,
        capsys: pytest.CaptureFixture[Prose],
    ) -> None:
        """JSON output with violations."""
        asc_file = tmp_path / "fail.asc"
        write_asc(
            asc_file,
            [
                can.Message(
                    timestamp=1.0,
                    arbitration_id=0x100,
                    data=bytearray([0xA0, 0x0F, 0, 0, 0, 0, 0, 0]),
                    is_extended_id=False,
                ),
            ],
        )

        code = main(
            [
                "check",
                "--dbc",
                str(dbc_file),
                "--checks",
                str(checks_file),
                "--json",
                str(asc_file),
            ]
        )
        assert code == 1
        expected: JSONValue = {
            "status": "violations",
            "total_frames": 1,
            "total_violations": 1,
            "total_unresolved": 0,
            "violations": [
                {
                    "check_index": 0,
                    "check_name": "Speed limit",
                    "severity": "critical",
                    "timestamp_us": 0,
                    "reason": (
                        "EngineSpeed = 1000 (formula: always(EngineSpeed <= 200)) [core:"
                        + " Atomic: predicate failed]"
                    ),
                    "signal_name": "EngineSpeed",
                    "actual_value": 1000,
                    "condition": "always(EngineSpeed <= 200)",
                }
            ],
            "unresolved": [],
        }
        assert capsys.readouterr().out == json.dumps(expected, indent=2) + "\n"

    def test_missing_log_file(
        self,
        dbc_file: Path,
        checks_file: Path,
    ) -> None:
        """Verify missing log file."""
        code = main(
            [
                "check",
                "--dbc",
                str(dbc_file),
                "--checks",
                str(checks_file),
                "/nonexistent/drive.asc",
            ]
        )
        assert code == 2

    def test_no_checks_specified(
        self,
        dbc_file: Path,
        tmp_path: Path,
    ) -> None:
        """Verify no checks specified."""
        asc_file = tmp_path / "empty.asc"
        write_asc(asc_file, [])
        code = main(
            [
                "check",
                "--dbc",
                str(dbc_file),
                str(asc_file),
            ]
        )
        assert code == 2

    def test_run_checks_raises_on_missing_logfile(self) -> None:
        """``run_checks`` rejects a missing logfile at its own entry.

        The failure must not surface from inside ``iter_can_log`` two calls
        deeper.  Programmatic API contract: ``FileNotFoundError`` at the
        orchestrator boundary so callers get a clear error site.
        """
        dbc: DBCDefinition = {
            "version": "",
            "messages": [],
            **empty_dbc_tier2(),
        }
        with pytest.raises(FileNotFoundError, match="log file not found"):
            run_checks(dbc, [], "/nonexistent/drive.asc")

    def test_run_checks_preloaded_client_matches_auto(
        self,
        dbc_file: Path,
        tmp_path: Path,
    ) -> None:
        """A preloaded client yields the same result as the auto-client path.

        The CLI passes its own client — already holding the DBC from the
        single load — so ``run_checks`` skips the redundant ``parse_dbc``.
        The outcome must be identical to the standalone ``client=None`` path
        that opens its own client and parses internally.
        """
        asc_file = tmp_path / "drive.asc"
        write_asc(
            asc_file,
            [
                can.Message(
                    timestamp=1.0,
                    arbitration_id=0x100,
                    data=bytearray([0x90, 0x01, 0, 0, 0, 0, 0, 0]),
                    is_extended_id=False,
                ),
            ],
        )
        dbc = dbc_to_json(dbc_file)

        auto = run_checks(dbc, [], str(asc_file))
        with AletheiaClient() as client:
            # Mirror the CLI: the session already holds the DBC before
            # run_checks is handed the client.
            client.parse_dbc(dbc)
            preloaded = run_checks(dbc, [], str(asc_file), client=client)

        assert preloaded.violations == auto.violations
        assert preloaded.unresolved == auto.unresolved
        assert preloaded.total_frames == auto.total_frames
