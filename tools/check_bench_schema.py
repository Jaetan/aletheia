# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Cross-binding benchmark-schema conformance gate.

Enforces the "same measurement, same name, every API language" rule: every
benchmark harness (Python / C++ / Go / Rust) must emit JSON matching
``benchmarks/SCHEMA.yaml`` for each mode -- identical CLI flags, ``results``
container, per-row key sets, and byte-identical human labels in the same order.

The gate drives each binding with a TINY workload per mode (the schema is
workload-independent) so it runs in seconds, and validates STRUCTURE ONLY --
never the measured values, which are host-dependent.  The one set of values it
does check is ``parameters``: the flags it passed must come back as the report
records them, so a report states what it ran.

It also reads ``benchmarks/run_all.sh`` as text, for the latency mode: every
lane is told every flag the schema pins, from one word, with a recorded
default, and its arguments reach the harness.

Binding availability:
  * Python is REQUIRED and always checked (the schema reference; interpreted, so
    its source IS what runs). Its absence is a hard failure — the gate is never
    vacuous.
  * C++ / Go / Rust are checked only under ``--built``, which REQUIRES their
    binaries to be present (a missing one fails). Off ``--built`` they are skipped:
    the caller (run_ci) does not build them, and an on-disk binary can be stale
    against the current source, which would be a false signal. The benchmark
    workflow builds all four in one job and runs with ``--built`` (full teeth).

Usage:
    python3 tools/check_bench_schema.py              # Python reference only
    python3 tools/check_bench_schema.py --built      # all four (must be built)
    python3 tools/check_bench_schema.py --self-test  # prove the gate has teeth
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType, cast

import yaml

from tools._common import BindingName
from tools._progress import reported, reporting

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence

REPO = Path(__file__).resolve().parent.parent
SCHEMA_PATH = REPO / "benchmarks" / "SCHEMA.yaml"
RUNNER_PATH = REPO / "benchmarks" / "run_all.sh"

# Per-mode tiny workloads -- enough to emit one row per lane/sweep, fast to run.
# Every CLI flag the SCHEMA pins for a mode is passed here (``--warmup 0`` keeps
# the workload tiny while still exercising the flag), so a binding that drops or
# renames a flag fails the gate instead of slipping through on its default.
MODE_ARGS: dict[str, list[str]] = {
    "throughput": ["--frames", "100", "--runs", "1", "--warmup", "0", "--lane", "0", "--json"],
    "latency": ["--ops", "50", "--warmup", "0", "--json"],
    "scaling": ["--quick", "--runs", "1", "--json"],
}

# A key the schema names, and the count a flag carries.
SchemaKey = NewType("SchemaKey", str)
Count = NewType("Count", int)

# Each mode's ``parameters`` as its report must record them: MODE_ARGS read back,
# every flag but --json under its name without the dashes, a flag followed by a
# value at that count, and a switch as true.
MODE_PARAMETERS = {
    mode: {
        SchemaKey(flag.removeprefix("--")): (
            Count(int(args[i + 1]))
            if i + 1 < len(args) and not args[i + 1].startswith("--")
            else True
        )
        for i, flag in enumerate(args)
        if flag.startswith("--") and flag != "--json"
    }
    for mode, args in MODE_ARGS.items()
}


# The one-lane run: throughput's arguments with the lane its report must hold
# alone, the CAN 2.0B frame-building lane, so every harness is held to running
# the lane it is asked for and no other.
ONE_LANE = Count(3)
_LANE_AT = MODE_ARGS["throughput"].index("--lane") + 1
ONE_LANE_ARGS = [
    *MODE_ARGS["throughput"][:_LANE_AT],
    str(ONE_LANE),
    *MODE_ARGS["throughput"][_LANE_AT + 1 :],
]


# A shell variable a lane of the runner fills, a benchmark mode, a flag a
# harness takes, the runner's text, the word a lane passes after a flag (a
# count or a variable) and a line of the gate's verdict.
LaneVariable = NewType("LaneVariable", str)
ModeName = NewType("ModeName", str)
Flag = NewType("Flag", str)
ShellText = NewType("ShellText", str)
CountWord = NewType("CountWord", str)
Finding = NewType("Finding", str)

# The runner's lanes, each a variable its case arm on the mode fills, and the
# binding whose harness reads it.
LANE_VARIABLES: dict[LaneVariable, BindingName] = {
    LaneVariable("PYTHON_ARGS"): BindingName("python"),
    LaneVariable("CPP_ARGS"): BindingName("cpp"),
    LaneVariable("GO_ARGS"): BindingName("go"),
    LaneVariable("RUST_ARGS"): BindingName("rust"),
}
# The modes whose lanes are held to every flag the schema pins. The throughput
# lanes pass no --warmup, which the schema pins for that mode, so they are not
# read.
RUNNER_MODES_HELD = (ModeName("latency"),)


def _told(arm: ShellText) -> dict[Flag, CountWord]:
    """Return each flag a case arm passes and the word after it: a count, a variable, or empty.

    Comments are set aside first, so a flag a comment names is not one the
    lane is told.
    """
    words = re.sub(r"#[^\n]*", "", arm)
    told: dict[Flag, CountWord] = {}
    for passed in re.finditer(
        r'(--[a-z][a-z0-9-]*)(?:\s+("?\$\{?[A-Z][A-Z0-9_]*\}?"?|[0-9]+))?', words
    ):
        word = (passed[2] or "").strip('"')
        # One spelling for a variable, braced or not: the word is what it names.
        if word.startswith("$"):
            word = "$" + word.strip("${}")
        told[Flag(passed[1])] = CountWord(word)
    return told


def lanes_missing_pinned_flags(
    runner: ShellText, mode: ModeName, pinned: Sequence[Flag]
) -> list[Finding]:
    """Return one line per lane of ``mode`` not told a pinned flag, or not told it alike.

    A harness run by hand warms and counts by its own defaults, and the four
    defaults do not agree, so a published number is one the runner's lane was
    told: every case arm of the mode that fills the lane's variable carries
    the flag, the variable is handed to the harness, a count passed from a
    variable, ``--warmup "$WARMUP"``, has a recorded default, ``WARMUP=500``,
    and the four lanes pass each flag from the one word, so a run that passes
    no flag still tells every lane the same number.
    """
    findings: list[Finding] = []
    counts: dict[Flag, set[CountWord]] = {}
    for variable, binding in LANE_VARIABLES.items():
        arms = [
            ShellText(found.group(1))
            for found in re.finditer(
                rf"^\s*{mode}\)\s+{variable}\b(.*?);;", runner, re.MULTILINE | re.DOTALL
            )
        ]
        if not arms:
            findings.append(
                Finding(f"[{binding} / {mode}] the runner has no lane arm for the mode")
            )
            continue
        if re.search(rf'"\$\{{{variable}\[@\]\}}"', runner) is None:
            findings.append(
                Finding(f"[{binding} / {mode}] {variable} is never handed to the harness")
            )
        for arm in arms:
            told = _told(arm)
            findings.extend(
                Finding(f"[{binding} / {mode}] the lane is not told {flag}, which the schema pins")
                for flag in pinned
                if flag not in told
            )
            for flag, count in told.items():
                if not count:
                    continue
                counts.setdefault(flag, set()).add(count)
                default = re.search(rf"^{count[1:]}=\d+$", runner, re.MULTILINE)
                if count.startswith("$") and default is None:
                    findings.append(
                        Finding(f"[{binding} / {mode}] {flag} passes {count}, which has no default")
                    )
    findings.extend(
        Finding(
            f"[{mode}] the lanes are told {flag} from different words: {', '.join(sorted(words))}"
        )
        for flag, words in counts.items()
        if flag in pinned and len(words) > 1
    )
    return findings


class Envelope(NamedTuple):
    """What a report carries beside its results, as the schema and MODE_ARGS pin it."""

    top: frozenset[SchemaKey]
    system: frozenset[SchemaKey]
    parameters: Mapping[SchemaKey, Count | bool]


class Binding(NamedTuple):
    """One benchmark harness: how to run it, and whether it is present."""

    name: str
    exe: Path
    cwd: Path
    available: bool
    required: bool
    # True: invoke ``exe -m benchmarks.<mode>``; False: pass <mode> positionally.
    python_module: bool


def _out(msg: str) -> None:
    _ = sys.stdout.write(msg + "\n")


def _err(msg: str) -> None:
    _ = sys.stderr.write(msg + "\n")


def _strs(value: object) -> list[str]:
    return cast("list[str]", value)


def _obj_map(value: object) -> dict[object, object]:
    return cast("dict[object, object]", value)


def lib_env() -> dict[str, str]:
    """Environment with ALETHEIA_LIB at the built core (as run_all.sh sets it)."""
    env = dict(os.environ)
    so = REPO / "build" / "libaletheia-ffi.so"
    if so.exists():
        env["ALETHEIA_LIB"] = str(so)
        env.setdefault("LD_LIBRARY_PATH", str(REPO / "build"))
    return env


def bindings(*, built: bool) -> list[Binding]:
    """Every binding.

    Python is interpreted, so its source IS what runs — always checkable and the
    schema reference. The compiled bindings (C++/Go/Rust) are checked ONLY in
    ``built`` mode, where the caller guarantees freshly-built binaries in the same
    job (the benchmark workflow). Off ``built`` mode (run_ci, which does not build
    the benchmark binaries) they are skipped: an on-disk binary can be STALE
    against the current source — mtime is unreliable across git checkouts/merges —
    so running it would be a false signal, not a check.
    """
    venv_py = REPO / "python" / ".venv" / "bin" / "python3"
    cpp_bin = REPO / "cpp" / "build" / "benchmark"
    go_bin = REPO / "go" / "benchmarks" / "benchmark"
    rust_bin = REPO / "rust" / "target" / "release" / "examples" / "benchmark"
    return [
        Binding(
            "python",
            venv_py,
            REPO / "python",
            available=venv_py.exists(),
            required=True,
            python_module=True,
        ),
        # In built mode a missing binary is a hard failure (the build step should
        # have produced it); off built mode the compiled bindings are skipped.
        Binding(
            "cpp",
            cpp_bin,
            REPO,
            available=(built and cpp_bin.exists()),
            required=built,
            python_module=False,
        ),
        Binding(
            "go",
            go_bin,
            REPO,
            available=(built and go_bin.exists()),
            required=built,
            python_module=False,
        ),
        Binding(
            "rust",
            rust_bin,
            REPO,
            available=(built and rust_bin.exists()),
            required=built,
            python_module=False,
        ),
    ]


def _argv(binding: Binding, mode: str, *, one_lane: bool) -> list[str]:
    args = ONE_LANE_ARGS if one_lane else MODE_ARGS[mode]
    if binding.python_module:
        return [str(binding.exe), "-m", f"benchmarks.{mode}", *args]
    return [str(binding.exe), mode, *args]


def _run(binding: Binding, mode: str, *, one_lane: bool = False) -> dict[object, object]:
    """Run one binding in one mode, or its one-lane run, and return its parsed JSON payload."""
    # Fixed argv (no shell); each element is a str we constructed, not user input.
    proc = subprocess.run(
        _argv(binding, mode, one_lane=one_lane),
        cwd=binding.cwd,
        env=lib_env(),
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if proc.returncode != 0:
        message = f"exited {proc.returncode}: {proc.stderr.strip()[:500]}"
        raise RuntimeError(message)
    try:
        parsed: object = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        message = f"stdout is not valid JSON ({exc})"
        raise RuntimeError(message) from exc
    return _obj_map(parsed)


def _check_envelope(
    payload: dict[object, object], mode: str, name: str, envelope: Envelope
) -> list[str]:
    """Top-level envelope: key set, benchmark and language fields, system keys, parameters."""
    keys = sorted(str(k) for k in payload)
    if keys != sorted(envelope.top):
        return [f"top keys {keys} != {sorted(envelope.top)}"]
    errors: list[str] = []
    if payload.get("benchmark") != mode:
        errors.append(f"benchmark field {payload.get('benchmark')!r} != {mode!r}")
    if payload.get("language") != name:
        errors.append(f"language field {payload.get('language')!r} != {name!r}")
    system = _row_keys(payload.get("system"))
    system_keys = None if system is None else sorted(str(k) for k in system)
    if system_keys != sorted(envelope.system):
        errors.append(f"system keys {system_keys} != {sorted(envelope.system)}")
    # Each value is compared with its type: JSON true reads as equal to 1, and a
    # switch recorded as a count, or a count as a switch, is not what was run.
    parameters = payload.get("parameters")
    entries = _obj_map(parameters)
    recorded = (
        {str(k): (type(v), v) for k, v in entries.items()} if isinstance(parameters, dict) else None
    )
    if recorded != {str(k): (type(v), v) for k, v in envelope.parameters.items()}:
        errors.append(f"parameters {parameters!r} != {dict(envelope.parameters)!r}")
    return errors


def _row_keys(row: object) -> set[object] | None:
    """Return ``row``'s key set if it is an object, else None (a shape error)."""
    if not isinstance(row, dict):
        return None
    return set(cast("dict[object, object]", row).keys())


def _check_list_mode(results: object, row_keys: list[str], lanes: list[str]) -> list[str]:
    """List-container modes (throughput, latency): row keys + verbatim lanes."""
    if not isinstance(results, list):
        return [f"results is {type(results).__name__}, expected list"]
    rows = cast("list[object]", results)
    errors: list[str] = []
    want: set[object] = set(row_keys)
    for i, row in enumerate(rows):
        got = _row_keys(row)
        if got is None:
            errors.append(f"results[{i}] is {type(row).__name__}, expected object")
        elif got != want:
            errors.append(f"results[{i}] keys {sorted(map(str, got))} != {sorted(row_keys)}")
    names = [cast("dict[object, object]", r).get("name") for r in rows if isinstance(r, dict)]
    if names != lanes:
        errors.append(f"lane names/order {names} != {lanes}")
    return errors


def _check_sweep(sub: str, rows_obj: object, want_keys: list[str], want_count: int) -> list[str]:
    """One scaling sub-benchmark: it is a list, has ``want_count`` rows, keys match."""
    if not isinstance(rows_obj, list):
        return [f"results[{sub}] is {type(rows_obj).__name__}, expected list"]
    rows = cast("list[object]", rows_obj)
    errors: list[str] = []
    if len(rows) != want_count:
        errors.append(f"results[{sub}] has {len(rows)} rows, expected {want_count} (--quick)")
    want: set[object] = set(want_keys)
    for i, row in enumerate(rows):
        got = _row_keys(row)
        if got != want:
            shown = sorted(map(str, got)) if got is not None else type(row).__name__
            errors.append(f"results[{sub}][{i}] keys {shown} != {sorted(want_keys)}")
    return errors


def _check_dict_mode(results: object, spec: dict[object, object]) -> list[str]:
    """Dict-container mode (scaling): sub-benchmarks, row keys, counts, labels."""
    if not isinstance(results, dict):
        return [f"results is {type(results).__name__}, expected dict"]
    payload = cast("dict[object, object]", results)
    subs = _strs(spec["sub_benchmarks"])
    if [str(k) for k in payload] != subs:
        return [f"sub-benchmark keys/order {list(payload.keys())} != {subs}"]
    row_keys = _obj_map(spec["row_keys"])
    counts = _obj_map(spec["quick_row_counts"])
    errors: list[str] = []
    for sub in subs:
        errors += _check_sweep(sub, payload[sub], _strs(row_keys[sub]), cast("int", counts[sub]))
    comp = cast("list[object]", payload.get("property_complexity", []))
    labels = [
        cast("dict[object, object]", r).get("complexity") for r in comp if isinstance(r, dict)
    ]
    if labels != _strs(spec["complexity_labels"]):
        errors.append(f"complexity labels/order {labels} != {spec['complexity_labels']}")
    return errors


def validate(
    name: str,
    mode: str,
    payload: dict[object, object],
    schema: dict[object, object],
    *,
    one_lane: Count | None = None,
) -> list[str]:
    """Return conformance errors (empty == conformant). Structure only.

    With ``one_lane``, the payload is a throughput run asked for that lane
    alone: its parameters record the lane, and its results hold that lane only.
    """
    spec = _obj_map(_obj_map(schema["modes"])[mode])
    envelope = _obj_map(schema["envelope"])
    parameters = MODE_PARAMETERS[mode]
    lanes = _strs(spec.get("lane_names", []))
    label = f"[{name} / {mode}]"
    if one_lane is not None:
        parameters = {**parameters, SchemaKey("lane"): one_lane}
        lanes = lanes[one_lane - 1 : one_lane]
        label = f"[{name} / {mode} --lane {one_lane}]"
    env_errors = _check_envelope(
        payload,
        mode,
        name,
        Envelope(
            top=frozenset(SchemaKey(k) for k in _strs(envelope["top_keys"])),
            system=frozenset(SchemaKey(k) for k in _strs(_obj_map(envelope["system_keys"])[name])),
            parameters=parameters,
        ),
    )
    if env_errors and env_errors[0].startswith("top keys"):
        return [f"{label} {e}" for e in env_errors]
    results = payload.get("results")
    if spec["results_container"] == "list":
        body = _check_list_mode(results, _strs(spec["row_keys"]), lanes)
    else:
        body = _check_dict_mode(results, spec)
    return [f"{label} {e}" for e in env_errors + body]


def check_all(schema: dict[object, object], *, built: bool) -> tuple[list[str], list[str]]:
    """Check every available binding in every mode. Returns (errors, notices)."""
    errors: list[str] = []
    notices: list[str] = []
    modes = _strs(_obj_map(schema["envelope"])["benchmarks"])
    for binding in reported(list(bindings(built=built)), Prose("bindings")):
        if not binding.available:
            if binding.required:
                detail = "expected a built benchmark binary" if built else "expected python/.venv"
                errors.append(f"REQUIRED binding {binding.name!r} unavailable ({detail})")
            else:
                notices.append(f"SKIP {binding.name}: not checked (pass --built after building it)")
            continue
        for mode in modes:
            try:
                payload = _run(binding, mode)
            except (RuntimeError, subprocess.TimeoutExpired) as exc:
                errors.append(f"[{binding.name} / {mode}] run failed: {exc}")
                continue
            errors.extend(validate(binding.name, mode, payload, schema))
        try:
            payload = _run(binding, "throughput", one_lane=True)
        except (RuntimeError, subprocess.TimeoutExpired) as exc:
            errors.append(f"[{binding.name} / throughput --lane {ONE_LANE}] run failed: {exc}")
            continue
        errors.extend(validate(binding.name, "throughput", payload, schema, one_lane=ONE_LANE))
    return errors, notices


def _self_test(schema: dict[object, object]) -> int:
    """Prove the gate has teeth: mutated payloads MUST be rejected."""
    tp = _obj_map(_obj_map(schema["modes"])["throughput"])
    keys = _strs(tp["row_keys"])
    lanes = _strs(tp["lane_names"])
    good_rows: list[object] = [{**dict.fromkeys(keys, 0), "name": n} for n in lanes]
    system_keys = _strs(_obj_map(_obj_map(schema["envelope"])["system_keys"])["python"])
    parameters = dict(MODE_PARAMETERS["throughput"])
    good: dict[object, object] = {
        "benchmark": "throughput",
        "language": "python",
        "timestamp": "t",
        "system": dict.fromkeys(system_keys, "x"),
        "parameters": parameters,
        "results": good_rows,
    }
    if validate("python", "throughput", good, schema):
        _err("SELF-TEST FAIL: a conformant payload was rejected")
        return 1
    first = cast("dict[object, object]", good_rows[0])
    mutations: list[tuple[str, object]] = [
        ("renamed lane", {**good, "results": [{**first, "name": "WRONG"}, *good_rows[1:]]}),
        (
            "dropped row key",
            {**good, "results": [dict.fromkeys(["name", "frames"], 0), *good_rows[1:]]},
        ),
        ("wrong container", {**good, "results": {"x": 1}}),
        ("reordered lanes", {**good, "results": list(reversed(good_rows))}),
        ("dropped system key", {**good, "system": dict.fromkeys(system_keys[1:], "x")}),
        (
            "dropped parameter",
            {**good, "parameters": {k: v for k, v in parameters.items() if k != "warmup"}},
        ),
        ("a parameter not the one run", {**good, "parameters": {**parameters, "warmup": 2}}),
        ("a count recorded as a switch", {**good, "parameters": {**parameters, "runs": True}}),
    ]
    for label, bad in mutations:
        if not validate("python", "throughput", _obj_map(bad), schema):
            _err(f"SELF-TEST FAIL: gate accepted a bad payload ({label})")
            return 1
    one = {
        **good,
        "parameters": {**parameters, "lane": ONE_LANE},
        "results": good_rows[ONE_LANE - 1 : ONE_LANE],
    }
    if validate("python", "throughput", one, schema, one_lane=ONE_LANE):
        _err("SELF-TEST FAIL: a conformant one-lane payload was rejected")
        return 1
    one_lane_mutations = [
        ("a one-lane run reporting every lane", {**one, "results": good_rows}),
        ("a one-lane run reporting another lane", {**one, "results": good_rows[:1]}),
        ("a one-lane run not recording its lane", {**one, "parameters": parameters}),
    ]
    for label, bad in one_lane_mutations:
        if not validate("python", "throughput", _obj_map(bad), schema, one_lane=ONE_LANE):
            _err(f"SELF-TEST FAIL: gate accepted a bad payload ({label})")
            return 1
    rejected = len(mutations) + len(one_lane_mutations)
    _out(f"self-test: all {rejected} injected mutations were rejected -- gate has teeth")
    return 0


class _Options(argparse.Namespace):
    """What the command line asks for."""

    self_test: bool
    built: bool


def main() -> int:
    """Parse args, run the self-test or the cross-binding conformance check."""
    parser = argparse.ArgumentParser(description="Cross-binding benchmark-schema gate")
    parser.add_argument(
        "--self-test", action="store_true", help="Prove the gate rejects drift, then exit"
    )
    built_help = (
        "Also check the C++/Go/Rust binaries (REQUIRED to be present + freshly built). "
        + "Without it only the Python reference is checked — the compiled binaries are "
        + "skipped, since an on-disk binary may be stale against the current source. Use "
        + "in the benchmark workflow, which builds all four in the same job."
    )
    parser.add_argument("--built", action="store_true", help=built_help)
    args = parser.parse_args(namespace=_Options())

    raw: object = yaml.safe_load(SCHEMA_PATH.read_text(encoding="utf-8"))
    schema = _obj_map(raw)

    if args.self_test:
        return _self_test(schema)

    lane_findings: list[Finding] = []
    for mode in RUNNER_MODES_HELD:
        # --json is passed outside the mode's arm by every lane alike, and the
        # run below reads the report it asks for.
        pinned = [
            Flag(flag)
            for flag in _strs(_obj_map(_obj_map(schema["modes"])[mode])["flags"])
            if flag != "--json"
        ]
        lane_findings.extend(
            lanes_missing_pinned_flags(
                ShellText(RUNNER_PATH.read_text(encoding="utf-8")), mode, pinned
            )
        )
    run_errors, notices = check_all(schema, built=args.built)
    errors = [*lane_findings, *run_errors]
    for notice in notices:
        _out(f"  {notice}")
    if errors:
        _err(f"\ncheck-bench-schema: FAIL ({len(errors)} conformance error(s))")
        for error in errors:
            _err(f"  x {error}")
        return 1
    _out("check-bench-schema: ok -- all available bindings conform to benchmarks/SCHEMA.yaml")
    return 0


if __name__ == "__main__":
    sys.exit(reporting(main, Prose("check-bench-schema")))
