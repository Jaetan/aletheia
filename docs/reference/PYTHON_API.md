# Aletheia Python API Guide

**Purpose**: Reference for Aletheia's Python API — the raw DSL (Signal, Predicate, Property) and `AletheiaClient`. Version in [DISTRIBUTION.md](../development/DISTRIBUTION.md).

> **Higher-level interfaces**: If you don't need full LTL control, see the
> [Interface Guide](INTERFACES.md) for the Check API, YAML, and Excel loaders.
> **CLI**: See the [CLI Reference](CLI.md) for command-line usage.
> **Other bindings**: This guide documents the Python binding. C++ and Go ship
> the same verified core with equivalent APIs — see `cpp/include/aletheia/*.hpp`
> for C++ (especially `check.hpp`, `client.hpp`, `ltl.hpp`) and
> `go doc github.com/Jaetan/aletheia/go/v5/aletheia` for Go. The
> [Interface Guide § Binding parity](INTERFACES.md#binding-parity) summarizes
> feature availability per binding.

---

## Contents

- [Quick Start](#quick-start)
- [Python DSL Reference](#python-dsl-reference)
- [Complete Examples](#complete-examples)
- [AletheiaClient API](#aletheiaclient-api)
- [Signal Operations](#signal-operations)
- [Converting .dbc Files](#converting-dbc-files)
- [Error Handling](#error-handling)
- [Performance Tips](#performance-tips)
- [DSL Class Reference](#dsl-class-reference)
- [CAN Log Reader](#can-log-reader)
- [Enriched Violations](#enriched-violations)
- [Structured Logging](#structured-logging)
- [Exceptions](#exceptions)
- [Utility Functions](#utility-functions)
- [See Also](#see-also)

---

## Quick Start

```python
from aletheia import AletheiaClient, Signal
from aletheia.dbc import dbc_to_json
from aletheia.can_log import iter_can_log   # `pip install aletheia[can]`

# Load DBC file (converts .dbc to JSON automatically)
dbc_json = dbc_to_json("vehicle.dbc")

# Define property using fluent DSL: "Speed must always be less than 250 km/h"
property = Signal("VehicleSpeed").less_than(250).always()

# `data` must be a `bytes` / `bytearray` of the correct length for the DLC.
# Three common ways to produce it:
#   1. From a recorded trace file (.blf / .asc / .log / .mf4):
#        for ts, can_id, dlc, data, _extended, _brs, _esi in iter_can_log("drive.blf"):
#   2. From a hex string (useful for hand-written test cases):
#        ts, can_id, dlc, data = 0, 0x100, 8, bytes.fromhex("E803000000000000")
#   3. From a literal byte sequence:
#        ts, can_id, dlc, data = 0, 0x100, 8, bytes([0xE8, 0x03, 0, 0, 0, 0, 0, 0])

with AletheiaClient() as client:
    client.parse_dbc(dbc_json)
    client.set_properties([property.to_dict()])
    client.start_stream()

    for ts, can_id, dlc, data, _extended, _brs, _esi in iter_can_log("drive.blf"):
        response = client.send_frame(ts, can_id, dlc, data)

        if response.get("type") == "property_batch":
            fails = [e for e in response["results"] if e["status"] == "fails"]
            if fails:
                print(f"Violation at {fails[0]['timestamp']}us")
                break

    client.end_stream()
```

---

## Python DSL Reference

### Signal Predicates

The `Signal` class provides fluent methods for building atomic predicates.

#### Basic Comparisons

```python
from fractions import Fraction

from aletheia import Signal, start_runtime

start_runtime(1)

# Equality
Signal("Gear").equals(0)                    # Gear is in park (0)

# Relational operators
Signal("Speed").less_than(220)              # Speed < 220 km/h
Signal("Speed").greater_than(0)             # Speed > 0
Signal("Speed").less_than_or_equal(200)     # Speed <= 200
Signal("Speed").greater_than_or_equal(60)   # Speed >= 60

# Range checking — decimals are exact Fractions (the float principle: no float)
Signal("BatteryVoltage").between(Fraction("11.5"), Fraction("14.5"))  # 11.5 <= v <= 14.5
```

#### Change Detection

```python
from aletheia import start_runtime

start_runtime(1)

# Directional change — sign of delta determines direction
Signal("Speed").changed_by(-10)  # Speed decreased by 10+ km/h
Signal("RPM").changed_by(500)    # RPM increased by 500+
```

**Note**: `changed_by` is directional: positive delta checks `curr - prev >= delta`, negative delta checks `curr - prev <= delta`.

#### Stability

```python
from aletheia import start_runtime

start_runtime(1)

# Signal stayed within tolerance of previous value
Signal("Temperature").stable_within(2)  # Temperature stable within +/-2
```

**Note**: `stable_within` checks `|value_now - value_prev| <= tolerance`

---

### Temporal Operators

Build LTL formulas by chaining temporal operators on predicates.

#### Always (Globally)

Property must hold for all frames in the trace.

```python
from aletheia import start_runtime

start_runtime(1)

# Speed must always stay below 220 km/h
Signal("Speed").less_than(220).always()

# Gear must always be between 0 and 6
Signal("Gear").between(0, 6).always()
```

#### Eventually (Finally)

Property must hold at some point in the trace.

```python
from aletheia import start_runtime

start_runtime(1)

# Engine must eventually reach operating temperature
Signal("EngineTemp").greater_than(90).eventually()

# Door must eventually close
Signal("DoorClosed").equals(1).eventually()
```

#### Never

Property must never hold (always negated).

```python
from aletheia import start_runtime

start_runtime(1)

# Error code must never be 0xFF
Signal("ErrorCode").equals(0xFF).never()

# Speed must never exceed 300 km/h
Signal("Speed").greater_than(300).never()
```

#### Bounded Temporal Operators

```python
from aletheia import start_runtime

start_runtime(1)

# Must hold within time_us microseconds
brake_pressed.within(100_000)

# Must hold continuously for at least time_us microseconds
Signal("DoorClosed").equals(1).for_at_least(50_000)  # Debounced door sensor
```

#### Next Operator (Use with Caution)

The `Next` operator evaluates a formula at the next frame:

```python
from aletheia import start_runtime

start_runtime(1)

# Next: property must hold at next frame
Signal("Speed").less_than(100).next()
```

**WARNING: Next is rarely appropriate for CAN analysis**

**Why Next is problematic:**

1. **Timing Uncertainty**: CAN frames don't arrive at fixed intervals
   - Variable network load and ECU processing jitter (1-10ms typical)
   - Priority-based arbitration introduces delays
   - "Next frame" is ambiguous (next from same ECU? any ECU?)

2. **Brittle Properties**: Next-based properties are fragile
   - Break with minor timing changes
   - False positives from normal jitter
   - Don't capture intended temporal semantics

3. **Non-deterministic Ordering**:
   - What if a frame is missed or dropped?
   - Retransmissions complicate frame ordering
   - Multi-ECU systems have unpredictable interleaving

**Recommended Alternatives:**

| Use Case | Instead of Next | Use This |
|----------|----------------|----------|
| Time-bounded response | `brake.next()` | `brake.within(100)` - Within 100ms |
| State transition timing | `state_a.next()` | `state_a.metric_until(100, state_b)` |
| Sequence verification | `a.next()` then `b.next()` | `a.until(b)` - a holds until b |
| Eventual occurrence | `signal.next()` | `signal.eventually()` |

**When Next might be acceptable:**
- Analyzing synthetic traces with fixed timesteps (testing only)
- Frame-by-frame debugging (not production verification)
- Comparing against LTL textbook examples (educational)

**Bottom line:** Always prefer metric operators (`.within()`, `.metric_until()`) over Next for real CAN traces.

---

### Logical Composition

Combine predicates and properties using logical operators.

#### Predicate Composition

```python
from aletheia import start_runtime

start_runtime(1)

# Both conditions must hold
left_ok = Signal("LeftBrake").equals(1)
right_ok = Signal("RightBrake").equals(1)
both_brakes = left_ok.and_(right_ok).always()

# At least one condition must hold
error1 = Signal("Error1").equals(1)
error2 = Signal("Error2").equals(1)
any_error = error1.or_(error2).never()

# Negation
enabled = Signal("Enabled").equals(1).not_()
```

#### Property Composition

```python
from aletheia import start_runtime

start_runtime(1)

# AND: both properties must hold
speed_ok = Signal("Speed").less_than(220).always()
voltage_ok = Signal("Voltage").between(11, 14).always()
all_ok = speed_ok.and_(voltage_ok)

# OR: at least one property must hold
charging = Signal("Charging").equals(1).always()
engine_running = Signal("EngineRPM").greater_than(0).always()
powered = charging.or_(engine_running)
```

#### Implication

```python
from aletheia import start_runtime

start_runtime(1)

# Whenever the brake is pressed, the speed decreases within 100 ms
brake_pressed = Signal("BrakePedal").greater_than(0)
speed_decreasing = Signal("Speed").changed_by(-5)

brake_pressed.implies(speed_decreasing.within(100_000)).always()
```

#### Until

```python
from aletheia import start_runtime

start_runtime(1)

# Power mode transition: whenever the power is off, the start button stays
# released until the power mode reaches ACC
power_off = Signal("PowerMode").equals(0)
power_acc = Signal("PowerMode").equals(2)
power_start = Signal("StartButton").equals(1)

power_off.implies(power_start.not_().until(power_acc)).always()
```

---

### Advanced Temporal Operators

#### Release Operator

The Release operator is the dual of Until: `phi R psi` means psi holds until phi releases it (or forever if phi never holds).

```python
from aletheia import start_runtime

start_runtime(1)

# Brake must stay engaged until ignition turns on
ignition_on = Signal("Ignition").equals(1)
brake_engaged = Signal("Brake").equals(1)
property = ignition_on.release(brake_engaged)
```

**Semantics**: The right-hand side (brake_engaged) must remain true up to and including the frame the left-hand side (ignition_on) becomes true and "releases" the obligation. If the left side never holds, the right side must hold forever.

#### Metric Until

Time-bounded Until: `phi U_{<=t} psi` means phi holds until psi becomes true within t microseconds.

```python
from aletheia import start_runtime

start_runtime(1)

# Speed must stay above 50 until brake pressed (within 1 second)
speed_ok = Signal("Speed").greater_than(50)
brake = Signal("Brake").equals(1)
property = speed_ok.metric_until(1_000_000, brake)
```

**Use case**: State transitions with time constraints. The left property must hold continuously until the right property becomes true, and this must happen within the specified time bound.

#### Metric Release

Time-bounded Release: `phi R_{<=t} psi` means psi holds until phi releases it within t microseconds.

```python
from aletheia import start_runtime

start_runtime(1)

# Safety: Brake engaged through the first 5 seconds, released sooner once the ignition is on
ignition = Signal("Ignition").equals(1)
brake = Signal("Brake").equals(1)
property = ignition.metric_release(5_000_000, brake)
```

**Use case**: Safety properties with maximum delay constraints. The right property must hold until the left property releases it, with a maximum time bound.

#### Nested Temporal Helpers

Standalone helper functions for common nested LTL patterns. Importable directly from `aletheia`.

```python
from aletheia import infinitely_often, eventually_always, never
```

**`infinitely_often(formula)`** — G(F(phi)): property holds infinitely many times (liveness).

```python
from aletheia import start_runtime

start_runtime(1)

# Speed exceeds 100 infinitely often (repeated acceleration)
infinitely_often(Signal("Speed").greater_than(100))

# Equivalent fluent form:
Signal("Speed").greater_than(100).eventually().always()
```

**`eventually_always(formula)`** — F(G(phi)): property eventually holds forever (stability).

```python
from aletheia import start_runtime

start_runtime(1)

# Temperature eventually stabilizes below 70 degrees
eventually_always(Signal("Temperature").less_than(70))

# Equivalent fluent form:
Signal("Temperature").less_than(70).always().eventually()
```

**`never(formula)`** — G(not(phi)): property never holds (strongest safety).

```python
from aletheia import start_runtime

start_runtime(1)

# Critical fault never occurs
never(Signal("FaultCode").equals(0xFF))

# Equivalent fluent form:
Signal("FaultCode").equals(0xFF).never()
```

---

## Complete Examples

### Example 1: Speed Limit Checking

```python
from aletheia import AletheiaClient, Signal
from aletheia.dbc import dbc_to_json

# Load DBC
dbc = dbc_to_json("vehicle.dbc")

# Property: Speed must always stay below 250 km/h
property = Signal("VehicleSpeed").less_than(250).always()

# Check CAN trace
with AletheiaClient() as client:
    client.parse_dbc(dbc)
    client.set_properties([property.to_dict()])
    client.start_stream()

    for timestamp, can_id, dlc, data, _extended, _brs, _esi in frames:
        response = client.send_frame(timestamp, can_id, dlc, data)

        if response.get("type") == "property_batch":
            fails = [e for e in response["results"] if e["status"] == "fails"]
            if fails:
                print(f"Speed limit exceeded at {fails[0]['timestamp']}us")
                break

    client.end_stream()
```

---

### Example 2: Multiple Properties

```python
from fractions import Fraction

from aletheia import start_runtime

start_runtime(1)

properties = [
    # P1: Speed always in valid range
    Signal("VehicleSpeed").between(0, 300).always(),

    # P2: Brake pressure always in range (decimals are exact Fractions, never a float)
    Signal("BrakePressure").between(Fraction("0"), Fraction("6553.5")).always(),

    # P3: No hard braking (deceleration past 10 m/s²)
    Signal("Acceleration").less_than(-10).never(),

    # P4: The brake is eventually applied
    Signal("BrakeActive").equals(1).eventually()
]

with AletheiaClient() as client:
    client.parse_dbc(dbc)
    client.set_properties([p.to_dict() for p in properties])
    client.start_stream()

    for ts, can_id, dlc, data in trace:
        response = client.send_frame(ts, can_id, dlc, data)

        if response.get("type") == "property_batch":
            for entry in response["results"]:
                if entry["status"] == "fails":
                    # property_index / timestamp are ints (microseconds)
                    print(
                        f"Property {entry['property_index']} violated "
                        f"at {entry['timestamp']}us"
                    )

    client.end_stream()
```

---

### Example 3: Brake Safety Property

```python
from aletheia import start_runtime

start_runtime(1)

# Safety property: If brake pressure is applied, speed must decrease within 100ms

brake_pressed = Signal("BrakePressure").greater_than(0)
speed_decreasing = Signal("VehicleSpeed").changed_by(-5)  # Decreased by at least 5 km/h

property = brake_pressed.implies(speed_decreasing.within(100_000))

with AletheiaClient() as client:
    client.parse_dbc(dbc)
    client.set_properties([property.to_dict()])
    client.start_stream()

    violations = []
    for ts, can_id, dlc, data in trace:
        response = client.send_frame(ts, can_id, dlc, data)

        if response.get("type") == "property_batch":
            violations.extend(
                entry["timestamp"] for entry in response["results"] if entry["status"] == "fails"
            )

    client.end_stream()

    if violations:
        print(f"Brake safety violations: {len(violations)}")
        for ts in violations:
            print(f"   - {ts}us")
    else:
        print("Brake safety property satisfied")
```

---

### Example 4: Power Mode State Machine

```python
from aletheia import start_runtime

start_runtime(1)

# Property: once stopped, the vehicle does not accelerate until the brake is released

stopped = Signal("VehicleSpeed").equals(0)
released = Signal("BrakeActive").equals(0)
accelerating = Signal("Acceleration").greater_than(0)

property = stopped.implies(accelerating.not_().until(released)).always()

with AletheiaClient() as client:
    client.parse_dbc(dbc)
    client.set_properties([property.to_dict()])
    client.start_stream()

    for ts, can_id, dlc, data in trace:
        response = client.send_frame(ts, can_id, dlc, data)

        if response.get("type") == "property_batch":
            fails = [e for e in response["results"] if e["status"] == "fails"]
            if fails:
                print(f"Accelerated before the brake was released at {fails[0]['timestamp']}us")
                break

    client.end_stream()
```

---

## AletheiaClient API

`AletheiaClient` is the unified client for streaming LTL checking and signal operations. It loads `libaletheia-ffi.so` via ctypes and calls the Agda/Haskell core directly via FFI.

### Starting the runtime

`start_runtime(cores, *, lib_path=None) -> None`

The kernel reads every number a check carries, through `from_decimal` and the YAML and Excel loaders, on a GHC runtime that starts once per process: by `start_runtime`, or by the first client opened. A program that loads checks before it opens a client starts the runtime first; before any start, a number read raises `FFIError` (`GHC runtime not initialized: call aletheia.start_runtime or open a client before parsing decimals`). `cores` is the runtime's capability count, 1 for one bus; a count outside 1 to the CPUs the process may use raises `ValidationError`. A runtime already up keeps its count, and another count asked of it logs `rts.cores_mismatch` on the `aletheia` logger. `lib_path` names `libaletheia-ffi.so`, found as a client finds it when `None`.

```python
from pathlib import Path

from aletheia import AletheiaClient, load_checks, start_runtime

start_runtime(1)
safety_checks = load_checks(Path("safety_checks.yaml"))
with AletheiaClient(default_checks=safety_checks) as client:
    ...
```

### Constructor

```python
AletheiaClient(default_checks=None, rts_cores=None)
```

**Parameters**:
- `default_checks` (`list[CheckResult] | None`): Checks prepended to every `add_checks()` call. Useful for organization-wide safety baselines; checks holding numbers are loaded after `start_runtime`.
- `rts_cores` (`int | None`): Number of GHC runtime capabilities, or `None` (default) for the count running, 1 when nothing runs. Only relevant for multi-bus scenarios.

### Context Manager

```python
with AletheiaClient(default_checks=safety_checks) as client:
    # Shared library loaded, GHC runtime started unless it runs
    client.parse_dbc(dbc_json)

    # Signal operations work anytime after DBC loaded
    result = client.extract_signals(can_id=0x100, dlc=8, data=frame_bytes)

    # Streaming LTL checking
    client.add_checks(session_checks)  # merges defaults + session
    client.start_stream()
    for ts, can_id, dlc, data in trace:
        response = client.send_frame(ts, can_id, dlc, data)
    client.end_stream()
# State freed, RTS reference released
```

### Methods

#### `close() -> None`

Explicitly free state and release RTS reference. Called automatically when using the context manager (`with` block).

```python
# Preferred: context manager handles close() automatically
with AletheiaClient() as client:
    client.parse_dbc(dbc)
    # ... work ...
# close() called automatically on exit
```

#### `parse_dbc(dbc: DBCDefinition) -> ParsedDBCResponse | ErrorResponse`

Load DBC structure from JSON dictionary. Must be called first.

```python
from aletheia.dbc import dbc_to_json

dbc = dbc_to_json("vehicle.dbc")  # Convert .dbc file to JSON
response = client.parse_dbc(dbc)
assert response["status"] == "success"
```

**Raises**: `InputBoundExceededError` when the DBC is past one of the kernel's bounds (a list's cardinality, a text's length, a number's magnitude); its `kind`, `observed` and `limit` name the bound, and its `field` names the part of the DBC that crossed a size bound (see [Exceptions](#exceptions)).

#### `parse_dbc_text(text: str) -> ParsedDBCResponse | ErrorResponse`

Load a DBC from `.dbc` file text through the verified text parser, with the response shape of `parse_dbc()`.

**Raises**: `InputBoundExceededError` when the text is longer than `MAX_DBC_TEXT_BYTES`, or the DBC it holds is past one of the kernel's bounds, as `parse_dbc()` raises it.

#### `validate_dbc(dbc: DBCDefinition) -> ValidationResponse`

Validate a DBC definition for structural issues (overlapping signals, zero-length signals, etc.). Can be called anytime — does not require `parse_dbc()` and does not modify client state.

```python
result = client.validate_dbc(dbc)
if result["has_errors"]:
    for issue in result["issues"]:
        print(f"[{issue['severity']}] {issue['code']}: {issue['detail']}")
```

**Returns**: `{"status": "validation", "has_errors": bool, "issues": [{"severity": IssueSeverity, "code": IssueCode, "detail": str}, ...]}`

**Raises**: `InputBoundExceededError` when the DBC is past one of the kernel's bounds, as `parse_dbc()` raises it.

#### `format_dbc() -> DBCDefinition`

Export the currently-loaded DBC as a JSON dict. Requires a prior `parse_dbc()` call.

```python
dbc_out = client.format_dbc()
# dbc_out matches the DBCDefinition schema
```

#### `format_dbc_text(dbc: DBCDefinition) -> DBCTextResponse`

Render a DBC definition as `.dbc` file text through the verified formatter, returning the text only when it provably re-parses to the input. Does not require `parse_dbc()` and does not modify client state.

**Returns**: `{"status": "success", "text": str, "issues": [{"severity": IssueSeverity, "code": IssueCode, "detail": str}, ...]}`

**Raises**: `InputBoundExceededError` when the DBC is past one of the kernel's bounds, as `parse_dbc()` raises it; with `nodes` empty, the nodes derived from the message senders are bounded too. `TextRoundTripFailedError` when the emitted text does not re-parse to the input.

#### `add_checks(checks: list[CheckResult]) -> SuccessResponse | ErrorResponse`

Set LTL checks, merging with default checks from the constructor. Calls `set_properties()` which auto-derives enrichment diagnostics.

```python
from fractions import Fraction

from aletheia import checks, start_runtime

start_runtime(1)

check_list = [
    checks.signal("VehicleSpeed").never_exceeds(220),
    checks.signal("BrakePressure").stays_between(Fraction("0"), Fraction("6553.5")),
]
response = client.add_checks(check_list)
assert response["status"] == "success"
```

This is the preferred way to set checks when using the Check API or YAML/Excel loaders.

#### `set_properties(properties: list[LTLFormula]) -> SuccessResponse | ErrorResponse`

Set LTL properties to check (use `.to_dict()` on DSL properties).

```python
from aletheia import start_runtime

start_runtime(1)

properties = [
    Signal("VehicleSpeed").less_than(250).always(),
    Signal("Acceleration").between(-10, 10).always()
]

response = client.set_properties([p.to_dict() for p in properties])
assert response["status"] == "success"
```

#### `start_stream() -> SuccessResponse | ErrorResponse`

Begin streaming mode for LTL checking.

```python
response = client.start_stream()
assert response["status"] == "success"
```

#### `send_frame(timestamp: int, can_id: int, dlc: int, data: bytearray, *, extended: bool = False, brs: bool | None = None, esi: bool | None = None) -> AckResponse | PropertyBatchResponse | ErrorResponse`

Send a CAN frame for incremental checking.

**Parameters**:
- `timestamp`: Microseconds (integer)
- `can_id`: 0-2047 (standard) or 0-536870911 (extended)
- `dlc`: DLC code (0-8 for CAN 2.0B, 0-15 for CAN-FD)
- `data`: Payload as `bytearray` (must match `dlc_to_bytes(dlc)`; mismatch raises `ValidationError` client-side)
- `extended`: `True` for 29-bit extended CAN IDs (default `False`)
- `brs`: CAN-FD Bit Rate Switch (`None` on CAN 2.0B frames)
- `esi`: CAN-FD Error State Indicator (`None` on CAN 2.0B frames)

**Returns** (acknowledged):
~~~text
{"status": "ack"}
~~~

**Returns** (verdicts): A `property_batch` response — `{"type": "property_batch", "results": [...]}` — where each entry carries `status` (`fails`/`holds`/`unresolved`), `property_index`, `timestamp`, and (when checks are registered via `add_checks()`) an `enrichment` block with signal values and formula descriptions. See [Enriched Violations](#enriched-violations) for the full response schema.

#### `send_frames(frames: list[CANFrameTuple]) -> list[AckResponse | PropertyBatchResponse]`

Send multiple CAN frames in a batch. Processing stops at the first error, raising `BatchError` with `partial_results` and `frame_index`.

```python continuation
from aletheia import CANFrameTuple

frames = [
    CANFrameTuple(1000, 0x100, 8, bytearray(b'\x20\x1C\x00\x00\x00\x00\x00\x00'), False),
    CANFrameTuple(2000, 0x100, 8, bytearray(b'\x40\x1C\x00\x00\x00\x00\x00\x00'), False),
]
responses = client.send_frames(frames)
violations = [
    entry
    for r in responses if r.get("type") == "property_batch"
    for entry in r["results"] if entry["status"] == "fails"
]
```

**Parameters**: List of `CANFrameTuple(timestamp, can_id, dlc, data, extended, brs, esi)`. The trailing `brs` / `esi` default to `None` for CAN 2.0B frames; supply `True` / `False` for CAN-FD when surfacing the Bit Rate Switch and Error State Indicator (ISO 11898-1:2015 §10.4.2 / §10.4.3).
**Returns**: List of responses in same order as input frames.

#### `send_frames_iter(frames: Iterable[CANFrameTuple]) -> Generator[FrameResult]`

Stream frames **lazily**, yielding one `FrameResult` per accepted frame — for live producers (a queue, socket, or generator) where materializing the whole batch first is wasteful or impossible. Cancellation is observed at frame boundaries via the generator protocol: breaking the `for` loop (or calling `.close()` on the generator) raises `GeneratorExit` and stops cleanly, with every already-yielded result committed in the stream state (the commit-prefix contract of [CANCELLATION.md](../architecture/CANCELLATION.md)). Violations are normal yielded results (`result.violation is not None`); a non-cancellation error (e.g. a non-monotonic timestamp) raises `BatchError` with an empty `partial_results` — the committed prefix was already yielded.

```python continuation
def live_frames():
    yield CANFrameTuple(3000, 0x100, 8, bytearray(8), False)
    yield CANFrameTuple(4000, 0x100, 8, bytearray(8), False)

for result in client.send_frames_iter(live_frames()):
    # result.violation is None for an accepted frame, or a property_batch verdict
    if result.violation is not None:
        _ = result.violation        # inspect / record the verdict
```

#### `send_error(timestamp: int) -> AckResponse`

Record a CAN **error event** (no ID, no payload) at the given microsecond timestamp — a controller-detected bus error. It is acknowledged without LTL evaluation (there is no payload to extract signals from). Raises `ProtocolError` if the core rejects it (e.g. a non-monotonic timestamp).

```python continuation
ack = client.send_error(5000)
assert ack["status"] == "ack"
```

#### `send_remote(timestamp: int, can_id: int, *, extended: bool = False) -> AckResponse`

Record a CAN **remote frame** (ID but no payload) — a request to transmit the data frame with a matching ID (CAN 2.0B only; deprecated in CAN-FD). Acknowledged without LTL evaluation. Pass `extended=True` for a 29-bit ID.

```python continuation
ack = client.send_remote(6000, 0x200)
assert ack["status"] == "ack"
```

#### `end_stream() -> CompleteResponse | ErrorResponse`

End streaming and get the final per-property results plus any diagnostics.

```python continuation
response = client.end_stream()
assert response["status"] == "complete"
results = response["results"]      # one finalization entry per registered property
warnings = response["warnings"]    # non-fatal diagnostics (usually empty)
```

The `warnings` list carries non-fatal kernel diagnostics. The only kind today is `uncached_atom` — emitted when a property references a signal that never appeared in the trace, so it could not be evaluated against that signal:

~~~text
{"kind": "uncached_atom", "property_index": 2, "detail": "Speed"}
~~~

New warning kinds are additive on the wire, so treat `kind` as an open string.

### Async client (`aletheia.asyncio`)

`aletheia.asyncio.AletheiaClient` mirrors the sync client with `async def` methods and an `async with` context manager — for `asyncio` applications. Cancellation propagates as `asyncio.CancelledError` at the same commit-prefix frame boundaries the sync client uses (see [Cancellation Contract](../architecture/CANCELLATION.md)).

```python
import asyncio
from aletheia.asyncio import AletheiaClient as AsyncClient

async def main() -> None:
    async with AsyncClient() as client:
        await client.parse_dbc(dbc)
        await client.start_stream()
        await client.send_frame(1000, 0x100, 8, bytearray(8))
        await client.end_stream()

asyncio.run(main())
```

Each sync call runs on a worker thread through `asyncio.to_thread`, so a long call never blocks the event loop. Tests hand the keyword-only `run_in_thread` an `aletheia.asyncio.testing.TurnExecutor`, which runs each call at its turn on the event loop instead: a call whose awaiter is cancelled before its turn never runs, as an executor drops a queued job, and `cancel_at(task, after=CallCount(n))` puts a cancellation on an exact call, so a test needs no thread, timer or second task. Its `queued` and `ran` count the calls it was handed and the calls that completed.

---

## Signal Operations

Signal operations work anytime after DBC is loaded - both inside and outside streaming mode.

#### `extract_signals(can_id: int, dlc: int, data: bytearray, *, extended: bool = False) -> SignalExtractionResult`

Extract all signals from a CAN frame.

```python
result = client.extract_signals(can_id=0x100, dlc=8, data=bytearray([0x20, 0x1C, 0, 0, 0, 0, 0, 0]))
speed = result.get("VehicleSpeed", default=0.0)
print(f"Speed: {speed} kph")

# Check for errors
if result.has_errors():
    print(f"Errors: {result.errors}")

# Check absent signals (multiplexed signals not present in this frame)
print(f"Absent: {result.absent}")
```

#### `update_frame(can_id: int, dlc: int, frame: bytearray, signals: dict[str, int | Fraction], *, extended: bool = False) -> bytearray`

Update specific signals in an existing frame. Returns a new frame (immutable). Each value is written exactly or refused, as `build_frame` describes.

```python
original = bytearray([0x20, 0x1C, 0, 0, 0, 0, 0, 0])
modified = client.update_frame(
    can_id=0x100,
    dlc=8,
    frame=original,
    signals={"VehicleSpeed": 130}
)
# original unchanged, modified has new speed value
```

#### `build_frame(can_id: int, dlc: int, signals: dict[str, int | Fraction], *, extended: bool = False) -> bytearray`

Build a CAN frame from signal values (starts with zero-filled frame). Each value is written exactly or refused: one outside the signal's declared range raises `ProtocolError` with code `frame_value_out_of_range`, one that no integer raw value scales to under the signal's factor and offset with `frame_value_not_representable`, and two requested signals sharing a bit with `frame_signals_overlap`. A written value reads back unchanged wherever the frame carries its signal: always, or for a multiplexed signal when its multiplexor's value selects it.

```python
frame = client.build_frame(can_id=0x100, dlc=8, signals={"VehicleSpeed": 72})
# Returns frame with VehicleSpeed encoded
```

---

## Converting .dbc Files

`dbc_to_json` is a thin wrapper over the verified Agda DBC parser; no
third-party dependency is required. It raises `InputBoundExceededError` for a
file larger than `MAX_DBC_TEXT_BYTES` or a DBC past one of the kernel's bounds.

```python
from aletheia.dbc import dbc_to_json

# Convert .dbc file to Aletheia JSON format
dbc_json = dbc_to_json("vehicle.dbc")
```

#### `convert_dbc_file(dbc_path, output_path=None) -> str`

Convert a `.dbc` file to Aletheia JSON format and optionally write it to a file. Returns the JSON string.

```python
from aletheia.dbc import convert_dbc_file

# Convert and write to file
convert_dbc_file("vehicle.dbc", "vehicle.json")

# Or just get the JSON string
json_str = convert_dbc_file("vehicle.dbc")
```

---

## Error Handling

### Shared Library Not Found

```python
# AletheiaClient auto-discovers libaletheia-ffi.so.
# If not found, it raises FileNotFoundError:
try:
    with AletheiaClient() as client:
        pass
except FileNotFoundError as e:
    print(f"Error: {e}")
    print("Build with: cabal run shake -- build")
```

### Invalid Frame Data

```python
from aletheia import ValidationError

# Data length vs DLC mismatch is caught client-side before FFI call
try:
    client.send_frame(1000, 256, dlc=8, data=bytearray([0xFF, 0xFF]))  # Only 2 bytes, DLC expects 8
except ValidationError as e:
    print(f"Error: {e}")  # payload length 2 does not match DLC 8
```

### Signal Not Found

A property naming a signal the DBC does not carry is refused with the error envelope, `code` `handler_unknown_signal`:

<!-- refuses: handler_unknown_signal -->
```python
from aletheia import start_runtime

start_runtime(1)

property = Signal("InvalidSignal").less_than(100).always()

response = client.set_properties([property.to_dict()])
if response["status"] == "error":
    print(f"Error: {response['message']}")  # SetProperties: signal 'InvalidSignal' not found in DBC
```

---

## Performance Tips

### Large Traces

For traces with millions of frames:

1. **Use AletheiaClient** (incremental processing)
2. **Don't load full trace into memory**
3. **Early termination** on first violation

```python
with AletheiaClient() as client:
    client.parse_dbc(dbc)
    client.set_properties([property.to_dict()])
    client.start_stream()

    for ts, can_id, dlc, data, _extended, _brs, _esi in iter_can_log("huge_trace.log"):
        response = client.send_frame(ts, can_id, dlc, data)

        if response.get("type") == "property_batch":
            fails = [e for e in response["results"] if e["status"] == "fails"]
            if fails:
                print(f"First violation at {fails[0]['timestamp']}us")
                break  # Early termination

    client.end_stream()
```

### Current Performance

See [BENCHMARKS.md](../development/BENCHMARKS.md) for the benchmark suite (cross-language runner + per-binding scripts) and [BENCHMARKS.md § Canonical Results](../development/BENCHMARKS.md#canonical-results) for the canonical throughput numbers.

---

## DSL Class Reference

### Signal

~~~text
# Numeric params are `int | Fraction` and REJECT float (the float principle).
# For an exact decimal, pass `from_decimal("11.5")` or `Fraction("11.5")`.
class Signal:
    def __init__(self, name: str)

    # Comparisons
    def equals(self, value: int | Fraction) -> Predicate
    def less_than(self, value: int | Fraction) -> Predicate
    def greater_than(self, value: int | Fraction) -> Predicate
    def less_than_or_equal(self, value: int | Fraction) -> Predicate
    def greater_than_or_equal(self, value: int | Fraction) -> Predicate
    def between(self, min_val: int | Fraction, max_val: int | Fraction) -> Predicate

    # Change detection (directional)
    def changed_by(self, delta: int | Fraction) -> Predicate

    # Stability (magnitude tolerance)
    def stable_within(self, tolerance: int | Fraction) -> Predicate
~~~

### Predicate

~~~text
class Predicate:
    # Temporal operators
    def always(self) -> Property        # G(p)
    def eventually(self) -> Property    # F(p)
    def never(self) -> Property         # G(not p)
    def next(self) -> Property          # X(p) — rarely useful, see warning above
    def within(self, time_us: int) -> Property       # F_{<=t}(p)
    def for_at_least(self, time_us: int) -> Property  # G_{<=t}(p)

    # Logical operators
    def and_(self, other: Predicate) -> Predicate
    def or_(self, other: Predicate) -> Predicate
    def not_(self) -> Predicate
    def implies(self, other: Union[Property, Predicate]) -> Property
~~~

### Property

~~~text
class Property:
    # Logical operators
    def and_(self, other: Property) -> Property
    def or_(self, other: Property) -> Property
    def not_(self) -> Property
    def implies(self, other: Union[Property, Predicate]) -> Property

    # Temporal operators (for nesting: G(F(p)), F(G(p)), etc.)
    def always(self) -> Property
    def eventually(self) -> Property
    def next(self) -> Property  # For nested formulas - see Next Operator warning
    def until(self, other: Property) -> Property
    def release(self, other: Property) -> Property
    def metric_until(self, time_us: int, other: Property) -> Property
    def metric_release(self, time_us: int, other: Property) -> Property

    # Serialization
    def to_dict(self) -> LTLFormula
~~~
<!-- Pseudo-signatures above are intentionally class-body-shape, not runnable Python;
     see CLAUDE.md § Doc-example harness. -->

---

## CAN Log Reader

Read industry-standard CAN log files directly into Aletheia.

### `load_can_log(path, **kwargs) -> list[CANFrameTuple]`

Load all CAN frames from a log file into memory.

```python
from aletheia.can_log import load_can_log

frames = load_can_log("drive.blf")
# frames is list[CANFrameTuple]; each entry is the 7-tuple
# (timestamp_us, can_id, dlc, data, extended, brs, esi).
```

### `iter_can_log(path, **kwargs) -> Iterator[CANFrameTuple]`

Lazily iterate CAN frames from a log file (O(1) memory).

```python
from aletheia.can_log import iter_can_log

client.start_stream()
for ts, can_id, dlc, data, _extended, _brs, _esi in iter_can_log("highway.asc"):
    response = client.send_frame(ts, can_id, dlc, data)
client.end_stream()
```

**Parameters** (both functions):
- `path`: Path to CAN log file (.asc, .blf, .csv, .db, .log, .mf4, .trc, in any case)
- `skip_error_frames`: Skip CAN error frames (default `True`)
- `skip_remote_frames`: Skip remote transmission requests (default `True`)
- `on_error`: what the reader does at a frame the log library reports it cannot read, at one whose time-stamp is no finite number and at one whose byte count no CAN frame has. `"skip"` (default) leaves it out; `"raise"` raises `ValueError` there (`ValidationError` for the byte count), and `ValidationError` when the program's logging turns off the warnings the library reports it with. `"raise"` also refuses with `ValueError`, before the first frame, a log cut short where its format shows the cut, compressed or not: a text log (`.asc`, `.csv`, `.log`, `.trc`) whose last line has no line end, or a `.blf` log whose size is not the size its header records, or whose header the library cannot read. The library reads such a log with wrong or missing frames, or fails with an error of its own. A compressed log is read once more for this check. In both modes, a compressed log whose compressed bytes end before their end marker raises `ValueError`, and so does a `.blf` log the library cannot read, damaged or cut. In both modes too, a `.blf` log whose objects do not chain from its header to its end raises `ValueError` (`the objects of <path> break at byte <n>: the log may be damaged`, n counted in decompressed bytes): in `"skip"` mode only when the log's size is the one its header records, so a cut log gives the frames before its cut. The library skips an object that is not a frame container without a word, so such a log could give no frame. The reader hands the library a `.blf` log in pieces, so a damaged size asks for no more memory than the log holds

**Supported formats**: `.asc`, `.blf`, `.csv`, `.db`, `.log`, `.mf4`, `.trc` (via python-can).

**Compressed files**: Gz-compressed log files (e.g., `.asc.gz`, `.blf.gz`) are supported transparently — the format is detected from the inner extension.

`aletheia.testing.run_checks` reads its log with `on_error="raise"`, and raises `ValueError` (`the log <path> gives no frame to check`) on a log that gives no frame, since a stream of no frame decides nothing about the vehicle.

---

## Enriched Violations

When checks are registered via `set_properties()` (or `add_checks()`), violation responses from `send_frame()` are automatically enriched with signal data:

```python
{
    "type": "property_batch",
    "results": [
        {
            "type": "property",
            "status": "fails",
            "property_index": 0,
            "timestamp": 4523000,
            "reason": "Always violated",  # core_reason (raw Agda string)
            "enrichment": {
                "signals": {"VehicleSpeed": 225.5},                    # extracted signal values
                "formula_desc": "always(VehicleSpeed < 220)",           # formula description
                "enriched_reason": "VehicleSpeed = 225.5 (formula: always(VehicleSpeed < 220))",
                "core_reason": "Always violated"                        # original Agda reason
            }
        }
    ]
}
```

Access the enriched fields via `response["results"][i]["enrichment"]["enriched_reason"]`, etc.
Without registered checks, each result carries only `property_index`, `timestamp`, and `reason` (no `enrichment` field).

---

## Structured Logging

The Python binding emits structured log records on the standard `logging.getLogger("aletheia")` logger and prints nothing until the host attaches a handler to that name (or any ancestor): a `NullHandler` on the package logger keeps every record off stderr, the WARNING-level failed-frame warnings included, as the C++, Go and Rust clients are silent until a logger is passed to them. No `WithLogger` constructor hook is needed; the binding follows Python's `logging` conventions for a library.

Every record carries:

- `record.msg` — a short event name like `stream.started` or `cache.miss` (human-greppable).
- `record.event` — the same name as a structured attribute, so JSON/OTel handlers can parse it.
- Additional `LogRecord` attributes for the event's fields (e.g. `frames`, `properties`, `reason`).

The event set mirrors `aletheia.client._log.LogEvent` and is kept identical across Python, C++ (`aletheia::Logger`), Go (`slog`), and Rust (`aletheia::log::Logger`) so a single log pipeline can consume all four bindings. The canonical event set (and its count) lives in [`docs/LOG_EVENTS.yaml`](../LOG_EVENTS.yaml).

For the handler-attach snippet (and its C++/Go/Rust equivalents), see
[INTERFACES.md § Structured Logging](INTERFACES.md#structured-logging). Once a
handler is attached to the `aletheia` logger at INFO, `AletheiaClient` lifecycle
events (`dbc.parsed`, `properties.set`, `stream.started`, `stream.ended`) appear;
per-frame events (`frame.processed`, `cache.hit` / `cache.miss`) are at DEBUG and
stay silent unless the level is lowered.

**Performance note**: `log_event` short-circuits on `logger.isEnabledFor(level)` before allocating the `extra` dict, so the default (no DEBUG handler attached) costs a single method call per frame. A missing guard here was the root cause of an earlier Stream LTL regression, fixed in commit `1e40b4d`.

For the full event vocabulary and field list, see the `LogEvent` enum and its docstring in `aletheia/client/_log.py`.

---

## Exceptions

All Aletheia exceptions inherit from a common base class.  The kind hierarchy
mirrors Go's `ErrorKind`, C++'s `ErrorKind`, and Rust's `Error` enum so callers
can branch on the same conceptual error categories across all four bindings:

~~~
AletheiaError (base)
├── FFIError                  # Library load / runtime not started / FFI null pointer
├── StateError                # Wrong client lifecycle state (not initialized, no DBC, not streaming)
├── ProtocolError             # JSON parse error / wire-shape mismatch / Agda kernel ErrorResponse (carries .code)
├── ValidationError           # Caller-supplied bad input (unknown signal, payload length, malformed CAN ID)
├── InputBoundExceededError   # Adversarial-input bound exceeded at a parser surface
├── DBCValidationFailedError  # DBC parsed but failed validation; carries .issues / .has_errors
├── TextRoundTripFailedError  # format_dbc_text's text does not re-parse to the input; carries .issues
├── BatchError                # send_frames stopped mid-batch; carries .partial_results
└── BinaryPathUnsupportedError # A Backend cannot serve a binary method; the client falls back to JSON
~~~

Every `AletheiaError` carries `message`, its text, which for an error the kernel answered is the kernel's message verbatim, and `code`, the `aletheia.ErrorCode` the kernel or the shim answered, or `None` for an error the binding raised on its own (a library that does not load, a runtime that is not up, a malformed reply, a loader's or `dbc_to_json`'s input past `MAX_DBC_TEXT_BYTES`); the binding's own bound checks of a command against `MAX_JSON_BYTES` and of a `parse_dbc_text` text against `MAX_DBC_TEXT_BYTES` carry `input_bound_exceeded`. It also carries `location` and `key`, both `None` until a YAML or Excel loader sets them with `locate(location, key)`: a loader that reads a number the kernel refuses raises the kernel's error, its type, code and fields unchanged, located where it read the number (`Check 'Speed limit'`, `Row 2`) under the key or the column header the number sat under (`value`, `Factor`). `str(err)` is `message` for an error no loader located, and `<location>: invalid '<key>': <message>` for one it did (`Row 2: invalid 'Factor': parse failed at line 1, column 4 (first unparseable statement starts at line 1, column 4)`). `dbc_to_json` alone leads the kernel's message with the file it read (`Failed to parse DBC file '<path>': <message>`).

`InputBoundExceededError` carries `kind` (one of the `BOUND_KIND_*` codes of `aletheia.limits`), `observed`, `limit` and `field`: the part of the input that crossed the bound, as the kernel names it (a DBC's `"senders array"` or `"version string"`, a decimal's `"decimal"`), or `None` for a bound that names no field. Every DBC command (`parse_dbc`, `parse_dbc_text`, `validate_dbc`, `format_dbc_text`, `dbc_to_json`, `dbc_to_text`) raises it for an input past a bound, and `from_decimal` and the YAML and Excel loaders raise it, `field` `"decimal"`, for a number with a component past `MAX_RATIONAL_COMPONENT_MAGNITUDE`. For a refusal the kernel sent, `message` is the kernel's message (`ParseDBC: senders array: array cardinality 10001 exceeds limit 10000`); for a bound the binding checks before the call (a DBC text past `MAX_DBC_TEXT_BYTES`, a command past `MAX_JSON_BYTES`), it is the binding's own text naming the kind, the observed value and the limit. The bounds are the `MAX_*` constants of `aletheia.limits`; a DBC text field (version, unit, comment, attribute name or value, value label) is bounded by `MAX_STRING_LENGTH_CHARACTERS`, counted in characters.

```python
from aletheia import (
    AletheiaError, FFIError, StateError, ProtocolError, ValidationError,
    InputBoundExceededError, BatchError,
)

try:
    client.parse_dbc(dbc)
except FFIError:
    # Shared library failed to load or initialize
    ...
except StateError:
    # Operation in wrong client state (not initialized, no DBC, not streaming)
    ...
except ProtocolError as e:
    # JSON parse error OR Agda kernel rejected with e.code (e.g. "frame_signal_not_found")
    ...
except ValidationError:
    # Caller-supplied input failed local validation
    ...
except AletheiaError:
    # Catch-all for any Aletheia error
    ...
```

---

## Utility Functions

These are importable from the top-level `aletheia` package.

#### `dlc_to_bytes(dlc: int) -> int`

Convert a DLC code (0-15) to payload byte count. CAN 2.0B: DLC 0-8 maps directly. See [PROTOCOL.md](../architecture/PROTOCOL.md#parsedbc) for the CAN-FD DLC-to-bytes mapping.

#### `bytes_to_dlc(byte_count: int) -> int`

Convert a byte count to the corresponding DLC code. Inverse of `dlc_to_bytes()`.

#### `dbc_to_text(dbc: DBCDefinition) -> str`

Convert a `DBCDefinition` dict to DBC file text format.

**Raises**: `InputBoundExceededError` when the DBC is past one of the kernel's bounds; `TextRoundTripFailedError` when the emitted text does not re-parse to the input.

#### DBC Query Helpers

Operate on `DBCMessage` / `DBCDefinition` TypedDicts from `aletheia.types`:

```python
from aletheia import message_by_id, is_multiplexed, always_present_signals

msg = message_by_id(dbc, 0x100)
if msg and is_multiplexed(msg):
    print(always_present_signals(msg))
```

| Function | Signature | Description |
|----------|-----------|-------------|
| `is_multiplexed` | `(msg) -> bool` | True if message has multiplexed signals |
| `always_present_signals` | `(msg) -> list[DBCSignal]` | Signals present in every frame |
| `multiplexed_signals` | `(msg) -> list[DBCSignal]` | Conditionally-present signals |
| `multiplexor_names` | `(msg) -> list[str]` | Distinct multiplexor signal names |
| `mux_values` | `(msg, multiplexor) -> list[int]` | Multiplex values for a multiplexor |
| `signals_for_mux_value` | `(msg, multiplexor, value) -> list[DBCSignal]` | Signals present for a given mux value |
| `message_by_id` | `(dbc, can_id, *, extended=False) -> DBCMessage \| None` | Look up message by CAN ID |
| `message_by_name` | `(dbc, name) -> DBCMessage \| None` | Look up message by name |
| `signal_by_name` | `(msg, name) -> DBCSignal \| None` | Look up signal by name |

---

## See Also

- **[Interface Guide](INTERFACES.md)** - Check API, YAML loader, Excel loader (higher-level interfaces)
- **[CLI Reference](CLI.md)** - Command-line interface
- [PROTOCOL.md](../architecture/PROTOCOL.md) - JSON protocol specification
- [DESIGN.md](../architecture/DESIGN.md) - System architecture
- [BUILDING.md](../development/BUILDING.md) - Build instructions
