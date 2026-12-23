# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Throughput Benchmark.

Measures frames per second through the full Aletheia pipeline:
Python -> FFI (ctypes) -> Haskell/MAlonzo/Agda -> back.

Tests both CAN 2.0B (8-byte) and CAN-FD (64-byte) frames.

Usage:
    python3 throughput.py [--frames N] [--runs N] [--warmup N]
"""

from __future__ import annotations

import argparse
import statistics
import sys
import time
from typing import TYPE_CHECKING, NamedTuple, TextIO, TypedDict

# Benchmarks import the *installed* package (``pip install -e .[dev]``) so
# that any wheel/setuptools shim overhead shows up in the numbers — matches
# how end users measure Aletheia in production.  Do not reintroduce
# ``sys.path.insert`` here; it hid the install-path cost from earlier runs.
from aletheia import AletheiaClient, start_runtime

# Shared benchmark vocabulary — frame specs, default property bundles, JSON
# envelope, system info.  Consolidated in ``_common.py`` to keep the suite
# files thin.
from benchmarks._common import (
    CAN20_SPEC,
    CANFD_SPEC,
    BenchmarkConfig,
    FrameCount,
    FrameSpec,
    LaneNumber,
    RunCount,
    ThroughputParameters,
    default_can20_properties,
    default_canfd_properties,
    emit_json_report,
    load_canfd_dbc,
    load_dbc,
    run_mode,
    run_streaming_benchmark,
)

if TYPE_CHECKING:
    from collections.abc import Callable

    from aletheia.common_types import ExitStatus
    from aletheia.types import DBCDefinition, LTLFormula


class _BenchResult(TypedDict):
    """Stats record for one benchmark scenario × N runs."""

    name: str
    num_frames: int
    num_runs: int
    mean: float
    stdev: float
    min: float
    max: float
    results: list[float]


class _JsonPayload(TypedDict):
    """JSON-report-shaped projection of a ``_BenchResult`` row."""

    name: str
    frames: int
    runs: int
    fps_mean: float
    fps_stdev: float
    fps_min: float
    fps_max: float
    us_per_frame: float


# ============================================================================
# Per-mode benchmark functions — each takes a FrameSpec to keep the
# parameter list narrow (was 4-5 args; now 3).
# ============================================================================


def benchmark_streaming(
    dbc: DBCDefinition,
    num_frames: int,
    spec: FrameSpec,
    properties: list[LTLFormula],
) -> float:
    """Benchmark streaming throughput. Returns frames per second."""
    fps, _elapsed = run_streaming_benchmark(dbc, num_frames, spec, properties)
    return fps


def benchmark_signal_extraction(
    dbc: DBCDefinition,
    num_frames: int,
    spec: FrameSpec,
) -> float:
    """Benchmark signal extraction throughput. Returns extractions per second."""
    with AletheiaClient() as client:
        client.parse_dbc(dbc)
        start = time.perf_counter()
        for _ in range(num_frames):
            client.extract_signals(can_id=spec.can_id, dlc=spec.dlc, data=spec.payload)
        elapsed = time.perf_counter() - start
    return num_frames / elapsed


def benchmark_frame_building(
    dbc: DBCDefinition,
    num_frames: int,
    spec: FrameSpec,
) -> float:
    """Benchmark frame building throughput. Returns builds per second."""
    with AletheiaClient() as client:
        client.parse_dbc(dbc)
        start = time.perf_counter()
        for _ in range(num_frames):
            client.build_frame(can_id=spec.can_id, dlc=spec.dlc, signals=spec.signals)
        elapsed = time.perf_counter() - start
    return num_frames / elapsed


# ============================================================================
# Runner
# ============================================================================


def run_benchmark(
    name: str,
    func: Callable[[int], float],
    cfg: BenchmarkConfig,
) -> _BenchResult:
    """Run a benchmark multiple times and collect statistics."""
    for _ in range(cfg.warmup_runs):
        func(cfg.num_frames // 10)  # Smaller warmup
    results = [func(cfg.num_frames) for _ in range(cfg.num_runs)]
    return {
        "name": name,
        "num_frames": cfg.num_frames,
        "num_runs": cfg.num_runs,
        "mean": statistics.mean(results),
        "stdev": statistics.stdev(results) if len(results) > 1 else 0.0,
        "min": min(results),
        "max": max(results),
        "results": results,
    }


class NamedBenchmark(NamedTuple):
    """A labelled throughput benchmark (name + a frames→fps runner)."""

    name: str
    run: Callable[[int], float]


def _build_benchmarks(
    dbc: DBCDefinition,
    canfd_dbc: DBCDefinition,
) -> list[NamedBenchmark]:
    """Build the (name, partial_fn) list driving the benchmark loop.

    Extracted from ``main`` so its local-variable count stays under the
    pylint ``too-many-locals`` cap; also makes the benchmark inventory
    easy to spot independently of the run loop.
    """
    can20_properties = default_can20_properties()
    canfd_properties = default_canfd_properties()
    # Builder scratchpad: the explicit element type gives the lambdas their
    # ``n: int`` context (pyright does not infer it through the NamedBenchmark
    # constructor), then each pair is wrapped into the public NamedBenchmark.
    raw: list[tuple[str, Callable[[int], float]]] = [
        # --- CAN 2.0B ---
        (
            "CAN 2.0B: Stream LTL (2 props)",
            lambda n: benchmark_streaming(dbc, n, CAN20_SPEC, can20_properties),
        ),
        ("CAN 2.0B: Signal Extraction", lambda n: benchmark_signal_extraction(dbc, n, CAN20_SPEC)),
        ("CAN 2.0B: Frame Building", lambda n: benchmark_frame_building(dbc, n, CAN20_SPEC)),
        # --- CAN-FD ---
        (
            "CAN-FD:   Stream LTL (3 props)",
            lambda n: benchmark_streaming(canfd_dbc, n, CANFD_SPEC, canfd_properties),
        ),
        (
            "CAN-FD:   Signal Extraction",
            lambda n: benchmark_signal_extraction(canfd_dbc, n, CANFD_SPEC),
        ),
        ("CAN-FD:   Frame Building", lambda n: benchmark_frame_building(canfd_dbc, n, CANFD_SPEC)),
    ]
    return [NamedBenchmark(*_entry) for _entry in raw]


# The lanes the throughput mode measures: three for each frame family.
THROUGHPUT_LANES = 6


def select_lane(benchmarks: list[NamedBenchmark], lane: LaneNumber) -> list[NamedBenchmark]:
    """Answer every lane for 0, and the ``lane``-th alone otherwise, counted from 1.

    One lane runs by itself for an instruction count that holds nothing else.
    """
    return benchmarks if lane == 0 else benchmarks[lane - 1 : lane]


def _print_summary(results: list[_BenchResult], file: TextIO) -> None:
    """Print the formatted summary table to the given stream."""
    print("\n" + "=" * 70, file=file)
    print("Summary", file=file)
    print("=" * 70, file=file)
    print(
        f"{'Benchmark':<35} {'Mean':>12} {'Stdev':>10} {'Min':>10} {'Max':>10}",
        file=file,
    )
    print("-" * 80, file=file)
    for r in results:
        print(
            f"{r['name']:<35} {r['mean']:>10,.0f}/s "
            + f"{r['stdev']:>9,.0f} {r['min']:>9,.0f} {r['max']:>9,.0f}",
            file=file,
        )
    print("=" * 70, file=file)


def _to_json_payload(r: _BenchResult) -> _JsonPayload:
    """Project one ``run_benchmark`` result dict into the JSON-report shape."""
    return {
        "name": r["name"],
        "frames": r["num_frames"],
        "runs": r["num_runs"],
        "fps_mean": round(r["mean"], 1),
        "fps_stdev": round(r["stdev"], 1),
        "fps_min": round(r["min"], 1),
        "fps_max": round(r["max"], 1),
        "us_per_frame": round(1_000_000 / r["mean"], 1) if r["mean"] > 0 else 0,
    }


class ThroughputOptions(argparse.Namespace):
    """The mode's flags."""

    frames: FrameCount
    runs: RunCount
    warmup: RunCount
    lane: LaneNumber
    json: bool


def parse_arguments() -> ThroughputOptions:
    """Read the mode's flags from the command line, refusing a lane the mode does not have."""
    parser = argparse.ArgumentParser(description="Throughput benchmark")
    parser.add_argument("--frames", type=int, default=10000, help="Frames per run")
    parser.add_argument("--runs", type=int, default=5, help="Number of runs")
    parser.add_argument("--warmup", type=int, default=2, help="Warmup runs")
    parser.add_argument(
        "--lane",
        type=int,
        default=0,
        help=f"Run only this lane, 1 to {THROUGHPUT_LANES} (default: 0, every lane)",
    )
    parser.add_argument("--json", action="store_true", help="Emit JSON to stdout")
    args = parser.parse_args(namespace=ThroughputOptions())
    if not 0 <= args.lane <= THROUGHPUT_LANES:
        parser.error(f"--lane must be between 0 and {THROUGHPUT_LANES}, got {args.lane}")
    return args


def _run() -> None:
    """Parse args, run the benchmark suite, emit summary."""
    args = parse_arguments()

    cfg = BenchmarkConfig(
        num_frames=args.frames,
        num_runs=args.runs,
        warmup_runs=args.warmup,
        json_output=args.json,
    )
    out = sys.stderr if cfg.json_output else sys.stdout

    print("=" * 70, file=out)
    print("Aletheia Throughput Benchmark", file=out)
    print("=" * 70, file=out)
    print(f"Frames per run: {cfg.num_frames:,}", file=out)
    print(f"Runs: {cfg.num_runs}", file=out)
    print(f"Warmup runs: {cfg.warmup_runs}", file=out)

    # Every client here runs on one core; the kernel checks the property
    # bundles as they are built, before any client opens.
    start_runtime(1)
    benchmarks = select_lane(_build_benchmarks(load_dbc(), load_canfd_dbc()), args.lane)

    results: list[_BenchResult] = []
    for name, func in benchmarks:
        print(f"\n{name}:", file=out)
        print("-" * 40, file=out)
        result = run_benchmark(name, func, cfg)
        results.append(result)
        for run_idx, fps in enumerate(result["results"]):
            print(f"  Run {run_idx + 1}/{cfg.num_runs}: {fps:,.0f} ops/sec", file=out)

    _print_summary(results, out)

    if cfg.json_output:
        parameters: ThroughputParameters = {
            "frames": args.frames,
            "runs": args.runs,
            "warmup": args.warmup,
            "lane": args.lane,
        }
        emit_json_report("throughput", parameters, [_to_json_payload(r) for r in results])


def main() -> ExitStatus:
    """CLI entry point: run the throughput benchmark, its report on stdout."""
    return run_mode("throughput", _run)


if __name__ == "__main__":
    sys.exit(main())
