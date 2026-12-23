# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Every checks file shipped or shown with a DBC runs against that DBC to a verdict.

The documents show each shipped checks file with a DBC and a log: README, the
quickstart, the tutorial and the CLI guide run ``vehicle_checks.yaml`` against
``vehicle.dbc`` over ``drive.log``, and README's code-free line runs the
filled-in template ``demo_workbook.xlsx``, which carries its own DBC sheet,
over the same log. The quickstart and the tutorial also show a checks file in a
YAML block for the reader to run against ``vehicle.dbc``. The kernel refuses a
check naming a signal its DBC does not carry, and a run whose every check stays
unresolved also exits 0, so each run here is held to its exit status and to the
whole report it writes, which names the checks it leaves unresolved: the checks
on the messages the log holds resolve. A checks file shipped, or a checks block
a document shows, without a pairing here fails the completeness case, which
names those shown with no DBC.
"""

from __future__ import annotations

import json
import re
from typing import TYPE_CHECKING, Final, NamedTuple, NewType

import pytest
from _cli_check_helpers import REPO_ROOT, CheckInputs, report, run_check, skip_without_ffi

from tools._common import RelPath, git_ls_files
from tools._markdown import fences, headings

from aletheia.common_types import ExitStatus, Prose

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.types import JSONValue

# The file name of a checks file shipped under examples/.
ShippedFile = NewType("ShippedFile", str)

_DEMO = REPO_ROOT / "examples" / "demo"


class Pairing(NamedTuple):
    """A shipped checks file run as the documents show it, and how that run ends.

    The run ends in its exit status and writes its report to standard output.
    """

    inputs: CheckInputs
    exit_status: ExitStatus
    stdout: Prose


# The report of vehicle_checks.yaml run against vehicle.dbc over drive.log.
_DEMO_DOCUMENT: JSONValue = {
    "status": "violations",
    "total_frames": 134,
    "total_violations": 18,
    "total_unresolved": 0,
    "violations": [
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 4710000,
            "reason": (
                "VehicleSpeed = 126 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": 126,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 4720000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 4810000,
            "reason": (
                "VehicleSpeed = 132 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": 132,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 4820000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 4910000,
            "reason": (
                "VehicleSpeed = 138 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": 138,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 4920000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5010000,
            "reason": (
                "VehicleSpeed = 144 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": 144,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5020000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5110000,
            "reason": (
                "VehicleSpeed = 150 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": 150,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5120000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5210000,
            "reason": (
                "VehicleSpeed = 143.33 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": {"numerator": 14333, "denominator": 100},
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5220000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5310000,
            "reason": (
                "VehicleSpeed = 136.66 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": {"numerator": 6833, "denominator": 50},
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5320000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5410000,
            "reason": (
                "VehicleSpeed = 130 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": 130,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5420000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5510000,
            "reason": (
                "VehicleSpeed = 123.33 (formula: always(VehicleSpeed <= 120)) [core:"
                + " Atomic: predicate failed]"
            ),
            "signal_name": "VehicleSpeed",
            "actual_value": {"numerator": 12333, "denominator": 100},
            "condition": "always(VehicleSpeed <= 120)",
        },
        {
            "check_index": 0,
            "check_name": "Speed limit",
            "severity": "safety",
            "timestamp_us": 5520000,
            "reason": ("violated: always(VehicleSpeed <= 120) [core: Atomic: predicate failed]"),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(VehicleSpeed <= 120)",
        },
    ],
    "unresolved": [],
}
_DEMO_REPORT = Prose(json.dumps(_DEMO_DOCUMENT, indent=2) + "\n")

# The report of the template run over drive.log.  The template's DBC sheet
# carries drive.log's two messages and the signals of its other checks, which
# the log never shows, so those checks stay unresolved.
_WORKBOOK_DOCUMENT: JSONValue = {
    "status": "unresolved",
    "total_frames": 134,
    "total_violations": 0,
    "total_unresolved": 8,
    "violations": [],
    "unresolved": [
        {
            "check_index": 1,
            "check_name": "Battery voltage range",
            "severity": "warning",
            "timestamp_us": 0,
            "reason": (
                "violated: always(11.5 <= BatteryVoltage <= 14.5) [core: Atomic:"
                + " predicate never resolved at end of stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(11.5 <= BatteryVoltage <= 14.5)",
        },
        {
            "check_index": 2,
            "check_name": "Coolant settling",
            "severity": "info",
            "timestamp_us": 0,
            "reason": (
                "violated: always within 5s (80 <= CoolantTemp <= 100) [core: Atomic:"
                + " predicate never resolved at end of stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": "always within 5s (80 <= CoolantTemp <= 100)",
        },
        {
            "check_index": 3,
            "check_name": "Fault code exclusion",
            "severity": "critical",
            "timestamp_us": 0,
            "reason": (
                "violated: never FaultCode = 255 [core: Atomic: predicate never resolved"
                + " at end of stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": "never FaultCode = 255",
        },
        {
            "check_index": 4,
            "check_name": "Parking brake",
            "severity": "info",
            "timestamp_us": 0,
            "reason": (
                "violated: always(ParkingBrake = 1) [core: Atomic: predicate never"
                + " resolved at end of stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(ParkingBrake = 1)",
        },
        {
            "check_index": 5,
            "check_name": "Battery floor",
            "severity": "critical",
            "timestamp_us": 0,
            "reason": (
                "violated: always(BatteryVoltage >= 11) [core: Atomic: predicate never"
                + " resolved at end of stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": "always(BatteryVoltage >= 11)",
        },
        {
            "check_index": 6,
            "check_name": "Brake light",
            "severity": "safety",
            "timestamp_us": 0,
            "reason": (
                "violated: always(not(BrakePedal > 50) or eventually within 100ms"
                + " (BrakeLight = 1)) [core: Atomic: predicate never resolved at end of"
                + " stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": (
                "always(not(BrakePedal > 50) or eventually within 100ms (BrakeLight =" + " 1))"
            ),
        },
        {
            "check_index": 7,
            "check_name": "Engine start",
            "severity": "warning",
            "timestamp_us": 0,
            "reason": (
                "violated: always(not(Ignition = 1) or eventually within 2s (EngineRPM >"
                + " 500)) [core: Atomic: predicate never resolved at end of stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": ("always(not(Ignition = 1) or eventually within 2s (EngineRPM > 500))"),
        },
        {
            "check_index": 8,
            "check_name": "Fuel warning",
            "severity": "info",
            "timestamp_us": 0,
            "reason": (
                "violated: always(not(FuelLevel < 10) or eventually within 50ms (1 <="
                + " FuelWarning <= 1)) [core: Atomic: predicate never resolved at end of"
                + " stream]"
            ),
            "signal_name": "",
            "actual_value": None,
            "condition": (
                "always(not(FuelLevel < 10) or eventually within 50ms (1 <= FuelWarning" + " <= 1))"
            ),
        },
    ],
}
_WORKBOOK_REPORT = Prose(json.dumps(_WORKBOOK_DOCUMENT, indent=2) + "\n")

_PAIRINGS = {
    # The matched set: drive.log speeds past the 120 kph limit.
    ShippedFile("vehicle_checks.yaml"): Pairing(
        CheckInputs(
            log=_DEMO / "drive.log",
            dbc=_DEMO / "vehicle.dbc",
            checks=_DEMO / "vehicle_checks.yaml",
            as_json=True,
        ),
        ExitStatus(1),
        _DEMO_REPORT,
    ),
    ShippedFile("demo_workbook.xlsx"): Pairing(
        CheckInputs(log=_DEMO / "drive.log", workbook=_DEMO / "demo_workbook.xlsx", as_json=True),
        ExitStatus(0),
        _WORKBOOK_REPORT,
    ),
}

# The checks file the documents show with no DBC: demo_yaml_loader.py loads it
# and compares it with the Check API, and nothing runs it.
_SHOWN_WITHOUT_A_DBC = frozenset({ShippedFile("demo_checks.yaml")})


class ShownBlock(NamedTuple):
    """A YAML block of checks a document shows, by its document and the heading above it."""

    doc: RelPath
    heading: Prose


# The blocks a document shows as a checks file to run against vehicle.dbc, each
# with the report its run over drive.log writes: the report of vehicle_checks.yaml.
_SHOWN_WITH_THE_DEMO_DBC = {
    ShownBlock(
        RelPath("docs/guides/QUICKSTART.md"), Prose("1. Define Checks (YAML)")
    ): _DEMO_REPORT,
    ShownBlock(
        RelPath("docs/guides/TUTORIAL.md"), Prose("Step 1: Write a YAML Checks File")
    ): _DEMO_REPORT,
}

# The blocks the interfaces reference shows to illustrate the schema, with no DBC.
_ILLUSTRATING_THE_SCHEMA = frozenset(
    ShownBlock(RelPath("docs/reference/INTERFACES.md"), Prose(heading))
    for heading in ("Simple Checks", "When/Then Checks", "Complete Example File", "Equivalence")
)

_CHECKS_DOCUMENT = re.compile(r"^checks:", re.MULTILINE)


def _shown_blocks(doc: RelPath) -> dict[ShownBlock, list[Prose]]:
    """Every YAML block of ``doc`` holding checks, under the heading above it, in order."""
    source = (REPO_ROOT / doc).read_text(encoding="utf-8")
    text = Prose(source)
    lines = source.splitlines()
    above = headings(text)
    shown: dict[ShownBlock, list[Prose]] = {}
    for fence in fences(text):
        if fence.info.split()[:1] != ["yaml"]:
            continue
        closing = next(n for n in range(fence.line, len(lines)) if lines[n].strip() == fence.markup)
        body = Prose("\n".join(lines[fence.line : closing]))
        if not _CHECKS_DOCUMENT.search(body):
            continue
        heading = max((h for h in above if h.line < fence.line), key=lambda h: h.line)
        shown.setdefault(ShownBlock(doc, heading.text), []).append(body)
    return shown


@pytest.mark.process(
    "git's own index decides which files are tracked, so only git lists the shipped checks"
    + " files and the documents whose checks blocks are held to a pairing"
)
def test_every_checks_file_shipped_or_shown_is_paired() -> None:
    """A checks file shipped or shown in a YAML block is run here, or is shown with no DBC."""
    tracked = git_ls_files(REPO_ROOT, "examples", "*.md")
    shipped = {
        ShippedFile(rel.rsplit("/", 1)[-1])
        for rel in tracked
        if rel.startswith("examples/") and rel.endswith((".yaml", ".xlsx"))
    }
    assert shipped == _PAIRINGS.keys() | _SHOWN_WITHOUT_A_DBC
    shown = {block for rel in tracked if rel.endswith(".md") for block in _shown_blocks(rel)}
    assert shown == _SHOWN_WITH_THE_DEMO_DBC.keys() | _ILLUSTRATING_THE_SCHEMA


# The blocks a document shows for the demo log, in one order.
_RUN_BLOCKS: Final = sorted(_SHOWN_WITH_THE_DEMO_DBC)


@pytest.mark.parametrize("block", _RUN_BLOCKS, ids=[block.doc for block in _RUN_BLOCKS])
def test_a_checks_file_a_document_shows_runs_to_its_verdict(
    block: ShownBlock, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The block, run as the document shows it over the demo log, resolves every check."""
    skip_without_ffi()
    (body,) = _shown_blocks(block.doc)[block]
    checks = tmp_path / "checks.yaml"
    _ = checks.write_text(body + "\n", encoding="utf-8")
    inputs = CheckInputs(
        log=_DEMO / "drive.log", dbc=_DEMO / "vehicle.dbc", checks=checks, as_json=True
    )
    result = run_check(inputs, monkeypatch)
    msg = report(result)
    # drive.log speeds past the 120 kph limit both blocks set.
    assert result.returncode == ExitStatus(1), msg
    assert result.stdout == _SHOWN_WITH_THE_DEMO_DBC[block], msg


@pytest.mark.parametrize("name", sorted(_PAIRINGS))
def test_a_shipped_checks_file_runs_to_its_verdict(
    name: ShippedFile, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The run ends in its verdict, with exactly the checks the log never shows unresolved."""
    skip_without_ffi()
    pairing = _PAIRINGS[name]
    result = run_check(pairing.inputs, monkeypatch)
    msg = report(result)
    assert result.returncode == pairing.exit_status, msg
    assert result.stdout == pairing.stdout, msg


def test_the_readme_shows_the_excel_line_over_the_template() -> None:
    """README shows the Excel line this module runs and names the workbook as its template."""
    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    assert "aletheia check --excel workbook.xlsx trace.log" in readme.splitlines()
    assert "examples/demo/demo_workbook.xlsx" in readme
