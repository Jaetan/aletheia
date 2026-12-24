# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Engine-layer driver for :func:`run_checks` and its result types.

Streams a CAN log through :class:`AletheiaClient`, builds enriched
violations from the per-frame and end-of-stream responses, and returns
a :class:`CheckRunResult`.  CLI presentation lives in :mod:`aletheia.cli`;
this module deliberately contains no ``print`` / ``sys.exit`` calls so
it can be reused by ``aletheia.testing`` and external harnesses without
the CLI's exit-code coupling.

A refusal of the kernel (DBC parse, add-checks, start-stream, end-stream)
raises :class:`AletheiaError`, a missing log ``FileNotFoundError``, and a log
the reader cannot read ``ValueError``.  The CLI ends each with exit code 2.
"""

from __future__ import annotations

import importlib
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, TypedDict

import aletheia
from aletheia.client._client import AletheiaClient
from aletheia.client._response_parsers import entry_reason, entry_timestamp
from aletheia.client._types import AletheiaError, raise_on_error_response

if TYPE_CHECKING:
    from collections.abc import Iterator
    from fractions import Fraction

    from aletheia.checks import CheckResult
    from aletheia.client._types import CANFrameTuple
    from aletheia.types import (
        CompleteResponse,
        DBCDefinition,
        ErrorResponse,
        PropertyResultEntry,
    )


class Violation(TypedDict):
    """Single violation record produced by ``run_checks``.

    Stable wire shape consumed by the CLI's text/JSON output formatters,
    by ``aletheia.testing`` re-exports, and by benchmark harnesses that
    measure the full CLI pipeline.  Every field is required — no
    ``NotRequired`` keys — so consumers can index without guarding.
    """

    check_index: int
    check_name: str
    severity: str
    timestamp_us: int
    reason: str
    signal_name: str
    actual_value: Fraction | None
    condition: str


@dataclass(frozen=True, slots=True)
class CheckRunResult:
    """Aggregate result of a :func:`run_checks` invocation.

    ``unresolved`` carries end-of-stream finalization results whose three-valued
    Kleene verdict was Unknown (``status="unresolved"``), e.g. ``Always(p)``
    where ``p``'s signal was never observed — distinct from ``violations``,
    where the property was proved to fail.
    """

    violations: list[Violation]
    unresolved: list[Violation]
    total_frames: int


def _frames(log: Path) -> Iterator[CANFrameTuple]:
    """Read *log* strictly.

    python-can is an optional extra, and the package names the reader only where
    it is installed.  Where it is not, the import raises the error that says so.
    """
    _ = importlib.import_module("aletheia.can_log")
    return aletheia.iter_can_log(log, on_error="raise")


def _check_meta(
    prop_index: int,
    checks: list[CheckResult],
) -> tuple[str, str]:
    """Look up the check's name and severity at the kernel's property index.

    The kernel proves every property index below the number of checks it was
    handed, so *checks* is indexed directly.  A check without a name is shown
    as ``Check #<index>``.
    """
    check = checks[prop_index]
    return check.name or f"Check #{prop_index}", check.check_severity or ""


def _build_violation(
    response: PropertyResultEntry,
    checks: list[CheckResult],
) -> Violation:
    """Extract violation details from one enriched violation entry.

    Takes a single ``PropertyResultEntry`` (a ``status == "fails"`` entry
    from a ``PropertyBatchResponse.results``) rather than a top-level
    violation response.  The mid-stream path iterates the batch and calls
    this once per fails entry.

    Raises:
        ProtocolError: the entry lacks its ``timestamp``, or its ``reason``
            where the client attached no enrichment.

    """
    prop_index = response["property_index"]
    check_name, severity = _check_meta(prop_index, checks)

    signal_name = ""
    actual_value: Fraction | None = None
    enrichment = response.get("enrichment")
    if enrichment is not None:
        reason = enrichment["enriched_reason"]
        condition = enrichment["formula_desc"]
        if signals := enrichment["signals"]:
            signal_name = next(iter(signals))
            actual_value = signals[signal_name]
    else:
        reason = entry_reason(response)
        condition = ""

    timestamp_us = entry_timestamp(response)
    return {
        "check_index": prop_index,
        "check_name": check_name,
        "severity": severity,
        "timestamp_us": timestamp_us,
        "reason": reason,
        "signal_name": signal_name,
        "actual_value": actual_value,
        "condition": condition,
    }


def _build_eos_violation(
    result: PropertyResultEntry,
    checks: list[CheckResult],
) -> Violation:
    """Extract violation details from an end-of-stream finalization result.

    Raises:
        ProtocolError: the result lacks its ``reason`` where the client
            attached no enrichment.

    """
    prop_index = result["property_index"]
    check_name, severity = _check_meta(prop_index, checks)

    enrichment = result.get("enrichment")
    if enrichment is not None:
        reason = enrichment["enriched_reason"]
        condition = enrichment["formula_desc"]
    else:
        reason = entry_reason(result)
        condition = ""

    return {
        "check_index": prop_index,
        "check_name": check_name,
        "severity": severity,
        "timestamp_us": 0,
        "reason": reason,
        "signal_name": "",
        "actual_value": None,
        "condition": condition,
    }


def _process_frames(
    client: AletheiaClient,
    logfile: str,
    all_checks: list[CheckResult],
) -> tuple[list[Violation], int]:
    """Stream the log through ``client``; collect mid-stream fails violations.

    Streaming responses are uniformly ``PropertyBatchResponse`` for any
    property events; this iterates each fails entry.  Mid-stream
    satisfactions (status="holds") are not recorded as violations.

    The log is read strictly (``on_error="raise"``): a line the log library
    cannot read raises ``ValueError`` where it stands, and so does a text log
    whose last line has no line end.  A frame left out could turn a failing
    check into a pass.
    """
    violations: list[Violation] = []
    total_frames = 0
    for frame_index, can_frame in enumerate(_frames(Path(logfile))):
        total_frames += 1
        response = client.send_frame(
            can_frame.timestamp,
            can_frame.can_id,
            can_frame.dlc,
            can_frame.data,
            extended=can_frame.extended,
            brs=can_frame.brs,
            esi=can_frame.esi,
        )
        # A per-frame ErrorResponse (e.g. the kernel refusing a non-monotonic
        # timestamp) must NOT be silently dropped: a checker that skips frames
        # it could not evaluate and still reports "all checks passed" is
        # unsound — a false PASS from a verified safety tool. raise_on_error_response
        # raises BatchError (an AletheiaError → the CLI renders it and exits 2),
        # the same fail-fast contract send_frames already enforces.
        reply = raise_on_error_response(response, [], frame_index=frame_index)
        if "results" in reply:
            violations.extend(
                _build_violation(entry, all_checks)
                for entry in reply["results"]
                if entry.get("status") == "fails"
            )
    return violations, total_frames


def _process_end_stream(
    end_resp: CompleteResponse | ErrorResponse,
    all_checks: list[CheckResult],
) -> tuple[list[Violation], list[Violation]]:
    """Split the end-stream finalization results into fails + unresolved."""
    if end_resp["status"] == "error":
        raise AletheiaError(end_resp["message"], code=end_resp["code"])
    violations: list[Violation] = []
    unresolved: list[Violation] = []
    for result in end_resp["results"]:
        if result["status"] == "fails":
            violations.append(_build_eos_violation(result, all_checks))
        elif result["status"] == "unresolved":
            unresolved.append(_build_eos_violation(result, all_checks))
    return violations, unresolved


def _run_check_pipeline(
    client: AletheiaClient,
    checks: list[CheckResult],
    logfile: str,
    all_checks: list[CheckResult],
) -> CheckRunResult:
    """Add checks, stream *logfile*, and collect results on a loaded *client*.

    The client's session must already hold the DBC (``ReadyToStream``);
    ``default_checks`` are applied by the client at ``start_stream`` (from
    its constructor), so the caller must have built it with them.
    """
    resp = client.add_checks(checks)
    if resp["status"] != "success":
        raise AletheiaError(resp["message"], code=resp["code"])

    resp = client.start_stream()
    if resp["status"] != "success":
        raise AletheiaError(resp["message"], code=resp["code"])

    violations, total_frames = _process_frames(client, logfile, all_checks)
    # A stream of no frame decides nothing about the vehicle: no verdict is given,
    # and the stream is not ended, since its end gives one.
    if total_frames == 0:
        msg = f"the log {logfile} gives no frame to check"
        raise ValueError(msg)
    end_violations, unresolved = _process_end_stream(
        client.end_stream(),
        all_checks,
    )
    violations.extend(end_violations)
    return CheckRunResult(violations, unresolved, total_frames)


def run_checks(
    dbc: DBCDefinition,
    checks: list[CheckResult],
    logfile: str,
    default_checks: list[CheckResult] | None = None,
    *,
    client: AletheiaClient | None = None,
) -> CheckRunResult:
    """Stream a CAN log through the Aletheia engine.

    Returns a :class:`CheckRunResult` carrying the collected violations,
    end-of-stream unresolved results (three-valued Kleene Unknown), and
    the total frame count.

    When *client* is ``None`` (the default, for library callers) a
    temporary client is created and *dbc* is loaded via ``parse_dbc``.
    When a *client* is supplied, its session must already hold *dbc*
    (loaded by the caller) and built with the same *default_checks* — the
    redundant ``parse_dbc`` is skipped and *dbc* is used only for the
    None path. The CLI passes its already-loaded client so a `.dbc` file
    is parsed once, not twice.

    The log is read strictly (:func:`aletheia.can_log.iter_can_log`'s raise
    mode), and a log that gives no frame gives no verdict.

    Raises:
        FileNotFoundError: ``logfile`` does not exist.
        AletheiaError:     the kernel refused the DBC parse, the checks,
            the stream start or the stream end; its text is the kernel's
            message and its ``code`` the kernel's.
        ProtocolError:     a fails or unresolved result lacks a field the
            kernel writes on it.
        ValueError:        the reader refused the log, or the log gave no
            frame.

    """
    all_checks = (default_checks or []) + checks
    if not Path(logfile).exists():
        msg = f"log file not found: {logfile}"
        raise FileNotFoundError(msg)
    if client is not None:
        return _run_check_pipeline(client, checks, logfile, all_checks)
    with AletheiaClient(default_checks=default_checks) as owned:
        resp = owned.parse_dbc(dbc)
        if resp["status"] != "success":
            raise AletheiaError(resp["message"], code=resp["code"])
        return _run_check_pipeline(owned, checks, logfile, all_checks)


__all__ = [
    "CheckRunResult",
    "Violation",
    "run_checks",
]
