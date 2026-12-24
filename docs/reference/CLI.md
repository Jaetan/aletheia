# CLI Reference

**Purpose**: Command-line interface for Aletheia CAN signal verification. Version in [DISTRIBUTION.md](../development/DISTRIBUTION.md).

---

## Overview

The CLI is the no-Python-required entry point: install the package, then run
`aletheia` from any shell. You do **not** need to write Python to use it.

~~~bash
pip install aletheia        # provides the `aletheia` command
aletheia <subcommand> [options]
~~~

> If the `aletheia` command isn't on your `PATH` (e.g. a virtualenv that isn't
> activated), the exact equivalent is `python3 -m aletheia <subcommand> [options]`.

Subcommands: `check`, `validate`, `extract`, `signals`, `format-dbc`, `mux-query`, `template`.

**Exit codes** (all subcommands):
- `0` — success (or all checks passed)
- `1` — violations found (`check`) or validation failed (`validate`)
- `2` — error (bad arguments, missing files, parse failures, a report that cannot be written)

---

## check

Run LTL checks against a CAN log file.

~~~
aletheia check [--dbc FILE] [--checks FILE] [--excel FILE] [--defaults FILE] [--json] LOGFILE
~~~

**Arguments**:

| Argument | Required | Description |
|----------|----------|-------------|
| `LOGFILE` | yes | CAN log file (.asc, .blf, .csv, .db, .log, .mf4, .trc, in any case; .gz compressed supported) |
| `--dbc FILE` | \* | .dbc file (or .xlsx with DBC sheet) for signal definitions |
| `--checks FILE` | \* | .yaml or .xlsx file with check definitions |
| `--excel FILE` | \* | .xlsx workbook containing both DBC and Checks sheets |
| `--defaults FILE` | no | .yaml or .xlsx file with default checks (prepended before session checks) |
| `--json` | no | Output results as JSON |

\* At least one DBC source (`--dbc` or `--excel`) and one checks source (`--checks` or `--excel`) required.

**Text output** (from the shipped demo trio — `examples/demo/vehicle.dbc` +
`vehicle_checks.yaml` + `drive.log`, whose overspeed segment breaks the 120 kph
`VehicleSpeed` limit):
~~~
Aletheia — CAN Signal Verification

DBC:    vehicle.dbc
Checks: vehicle_checks.yaml (3 checks)
Log:    drive.log

Streaming 134 frames...

RESULT: 18 violations found

  1. [t=4710.000ms] Speed limit (safety)
     VehicleSpeed = 126 (formula: always(VehicleSpeed <= 120)) [core: Atomic: predicate failed]

  ... (18 violations total)

Summary: 18 violations, 0 unresolved in 3 checks, 134 frames processed
~~~

**JSON output** (`--json`, same run — the `violations` array is abridged here to
two of its 18 entries):
~~~json
{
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
      "reason": "VehicleSpeed = 126 (formula: always(VehicleSpeed <= 120)) [core: Atomic: predicate failed]",
      "signal_name": "VehicleSpeed",
      "actual_value": 126,
      "condition": "always(VehicleSpeed <= 120)"
    },
    {
      "check_index": 0,
      "check_name": "Speed limit",
      "severity": "safety",
      "timestamp_us": 5210000,
      "reason": "VehicleSpeed = 143.33 (formula: always(VehicleSpeed <= 120)) [core: Atomic: predicate failed]",
      "signal_name": "VehicleSpeed",
      "actual_value": {"numerator": 14333, "denominator": 100},
      "condition": "always(VehicleSpeed <= 120)"
    }
  ],
  "unresolved": []
}
~~~

Enriched fields (`signal_name`, `actual_value`, `condition`) are populated when check diagnostics are available.

Rational fields (e.g. `actual_value`) are never JSON floats: a value whose denominator is 1 is emitted as a bare integer (`126` above), otherwise as `{"numerator": N, "denominator": D}` (`143.33` → `14333/100`).

### Unresolved outcome

A check is **unresolved** when the stream ends with its verdict still `Unknown` — typically because a referenced signal was never observed in the log. Unresolved checks are neither passes nor violations; they are reported separately and do **not** affect the exit code (exit `0`).

Text output (a separate illustrative run — a check whose signal the log never carries; the shipped demo trio above has no unresolved checks):
~~~
RESULT: no violations, 1 unresolved

Unresolved (1 — signal never observed or verdict Unknown):
  1. [t=12450.000ms] Brake response (safety)
     Signal never observed

Summary: 0 violations, 1 unresolved in 3 checks, 12450 frames processed
~~~

In `--json` output the `unresolved` array holds records of the same shape as `violations`, and `total_unresolved` is its length.

---

## validate

Validate a DBC definition for structural issues (overlapping signals, zero-length signals, etc.).

~~~
aletheia validate [--dbc FILE] [--excel FILE] [--json]
~~~

**Arguments**:

| Argument | Required | Description |
|----------|----------|-------------|
| `--dbc FILE` | \* | .dbc file (or .xlsx with DBC sheet) |
| `--excel FILE` | \* | .xlsx workbook with DBC sheet |
| `--json` | no | Output as JSON |

\* At least one of `--dbc` or `--excel` required.

**Text output** (issues found):
~~~
Validation FAILED: 2 errors, 1 warnings

  1. [ERROR] signal_overlap: Signals 'Speed' and 'RPM' overlap in message 'EngineData'
  2. [ERROR] bit_length_zero: Signal 'Unused' has zero bit length in message 'Status'
  3. [WARNING] empty_message: Message 'Empty' has no signals defined

~~~

**Text output** (warnings only, no errors):
~~~
Validation passed with 1 warnings

  1. [WARNING] empty_message: Message 'Empty' has no signals defined

~~~

Warnings alone do not fail validation — this case still exits `0`.

**Text output** (no issues):
~~~
Validation passed: no issues found
~~~

**JSON output** (`--json`):
~~~json
{
  "status": "fail",
  "has_errors": true,
  "total_issues": 3,
  "issues": [
    {"severity": "error", "code": "signal_overlap", "detail": "Signals 'Speed' and 'RPM' overlap in message 'EngineData'"},
    {"severity": "error", "code": "bit_length_zero", "detail": "Signal 'Unused' has zero bit length in message 'Status'"},
    {"severity": "warning", "code": "empty_message", "detail": "Message 'Empty' has no signals defined"}
  ]
}
~~~

**Exit codes**:
- `0` — validation passed (no errors; warnings are OK)
- `1` — validation failed (at least one error)
- `2` — error, as for every subcommand

---

## extract

Decode signals from a single CAN frame.

~~~
aletheia extract --dbc FILE [--extended] [--json] CAN_ID DATA
~~~

**Arguments**:

| Argument | Required | Description |
|----------|----------|-------------|
| `CAN_ID` | yes | CAN ID as hex (`0x100`) or decimal (`256`) |
| `DATA` | yes | Frame data as hex (see formats below) |
| `--dbc FILE` | yes | .dbc or .xlsx file |
| `--json` | no | Output as JSON |
| `--extended` | no | Treat CAN ID as 29-bit extended |

**Hex data formats** (all equivalent):
~~~
401F7D0000000000
40 1F 7D 00 00 00 00 00
40:1F:7D:00:00:00:00:00
0x401F7D0000000000
~~~

**Text output**:
~~~
CAN ID 0x100 (EngineData):

  EngineSpeed          = 2000 rpm
  EngineTemp           = 85 C

Errors: none
Absent: none
~~~

**JSON output** (`--json`):
~~~json
{
  "can_id": 256,
  "extended": false,
  "values": {"EngineSpeed": 2000, "EngineTemp": 85},
  "errors": {},
  "absent": []
}
~~~

---

## signals

List all signals defined in a DBC file.

~~~
aletheia signals [--dbc FILE] [--excel FILE] [--json]
~~~

**Arguments**:

| Argument | Required | Description |
|----------|----------|-------------|
| `--dbc FILE` | \* | .dbc file |
| `--excel FILE` | \* | .xlsx workbook with DBC sheet |
| `--json` | no | Output as JSON (full DBC definition) |

\* At least one of `--dbc` or `--excel` required.

**Text output**:
~~~
Message 0x100 EngineData (DLC 8, sender ECU)
  EngineSpeed          bits[0:16]   LE  unsigned    x0.25 +0     rpm  [0, 8000]
  EngineTemp           bits[16:8]   LE  unsigned    x1 -40         C  [-40, 215]

Message 0x200 BrakeStatus (DLC 8, sender ECU)
  BrakePressure        bits[0:16]   LE  unsigned    x0.1 +0      bar  [0, 6553.5]

2 messages, 3 signals
~~~

---

## format-dbc

Re-export a DBC as canonical JSON via the Agda core. Loads the DBC, parses it through the FFI, then re-exports via `aletheia_format_dbc` — producing a normalized representation where numeric fields are exact rationals matching the Agda core. Equivalent to `AletheiaClient.format_dbc()`.

~~~
aletheia format-dbc [--dbc FILE] [--excel FILE]
~~~

**Arguments**:

| Argument | Required | Description |
|----------|----------|-------------|
| `--dbc FILE` | \* | .dbc file |
| `--excel FILE` | \* | .xlsx workbook with DBC sheet |

\* At least one of `--dbc` or `--excel` required.

**Output** (always JSON, pretty-printed):

~~~json
{
  "version": "",
  "messages": [
    {
      "id": 256,
      "name": "EngineData",
      "dlc": 8,
      "transmitter": "ECU",
      "signals": [ ... ]
    }
  ],
  ...
}
~~~

---

## Input Formats

### CAN Log Files

Supported via [python-can](https://python-can.readthedocs.io/):

| Extension | Format                       | Typical source                               |
|-----------|------------------------------|----------------------------------------------|
| `.asc`    | Vector ASCII                 | Vector CANoe, CANalyzer                      |
| `.blf`    | Vector Binary Logging Format | Vector CANoe, CANalyzer (preferred)          |
| `.csv`    | Comma-separated values       | python-can logger, custom scripts            |
| `.db`     | SQLite database              | python-can logger                            |
| `.log`    | candump log                  | `can-utils` candump on Linux (SocketCAN)     |
| `.mf4`    | ASAM MDF4                    | dSPACE, ETAS, Vector, Silver                 |
| `.trc`    | PEAK TRC                     | PEAK-System PCAN-View / PCAN-Explorer        |

All formats carry per-frame timestamps (µs precision or better), arbitration ID, DLC, payload, and the extended-ID flag. `.gz`-compressed variants of any of these load transparently.

### Capturing CAN traffic on Linux

When a simulation exposes CAN on a SocketCAN interface (real `canN` or virtual `vcanN`), capture with `candump` from [`can-utils`](https://github.com/linux-can/can-utils) — the resulting `.log` is a native Aletheia input, so no conversion step is needed.

~~~bash
# One-time: bring up a virtual CAN interface
sudo modprobe vcan
sudo ip link add dev vcan0 type vcan
sudo ip link set up vcan0

# Capture to a single file (candump .log format)
candump -L vcan0 > drive.log

# Or rotate into timestamped files in the current directory
candump -l vcan0   # writes candump-YYYY-MM-DD_hhmmss.log
~~~

Feed the capture straight into Aletheia:

~~~bash
aletheia check --dbc vehicle.dbc --checks vehicle_checks.yaml drive.log
~~~

Wireshark can also capture from SocketCAN, but it writes `pcap`, which is **not** a supported Aletheia input. Use `candump` when Aletheia is the target.

### Other simulation and logging toolchains

If your simulation is already running inside a commercial toolchain, prefer its native log format over re-capturing:

- **Vector CANoe / CANalyzer** — writes `.blf` (preferred, 10 ns timestamp precision) or `.asc`
- **dSPACE ControlDesk / SCALEXIO** — writes `.mf4`
- **ETAS INCA / ASCMO** — writes `.mf4`
- **Silver (QTronic)** — writes `.mf4` or `.asc`
- **PEAK-System PCAN-View / PCAN-Explorer** — writes `.trc`

All formats in the table above carry the timing and metadata Aletheia needs, so replay is lossless regardless of which toolchain produced the file.

---

## mux-query

Inspect the multiplexor structure of a DBC message.

~~~
aletheia mux-query [--dbc FILE] [--excel FILE] [--extended] [--mux NAME --value N] [--json] MESSAGE
~~~

`MESSAGE` is a CAN ID (hex `0x100` or decimal `256`) or a message name.

**Options**:

| Option | Description |
|--------|-------------|
| `--dbc FILE` | `.dbc` file |
| `--excel FILE` | `.xlsx` workbook with DBC sheet |
| `--extended` | Treat CAN ID as 29-bit extended (default: 11-bit standard) |
| `--mux NAME` | Multiplexor signal name (requires `--value`) |
| `--value N` | Multiplexor value (requires `--mux`) |
| `--json` | Output as JSON |

**Without `--mux`/`--value`**: prints a summary of all multiplexors and their values for the message.

**With `--mux`/`--value`**: lists the signals active when the named multiplexor has the given value.

**Examples**:

~~~bash
# Show multiplexor structure for message 0x100
$ aletheia mux-query --dbc vehicle.dbc 0x100
Message 0x100 EngineCmd (DLC 8)

  Multiplexors: Mode

  Mode:
    value 0: 2 signals (Idle_RPM, Idle_TargetTemp)
    value 1: 3 signals (Run_RPM, Run_TargetTemp, Run_Throttle)
    value 5: 2 signals (Diag_FaultCode, Diag_FaultData)

# List signals when multiplexor "Mode" has value 5
$ aletheia mux-query --dbc vehicle.dbc 0x100 --mux Mode --value 5
Message 0x100 EngineCmd (DLC 8)
Multiplexor Mode = 5: 2 signals present

  Diag_FaultCode       bits[16:8]    LE  unsigned    x1 +0           [0, 255]
  Diag_FaultData       bits[24:32]   LE  unsigned    x1 +0           [0, 4294967295]

# JSON output (summary)
$ aletheia mux-query --dbc vehicle.dbc 0x100 --json
{
  "message_id": 256,
  "message_name": "EngineCmd",
  "is_multiplexed": true,
  "multiplexors": [
    {
      "name": "Mode",
      "values": [
        {"value": 0, "signals": ["Idle_RPM", "Idle_TargetTemp"]},
        {"value": 1, "signals": ["Run_RPM", "Run_TargetTemp", "Run_Throttle"]},
        {"value": 5, "signals": ["Diag_FaultCode", "Diag_FaultData"]}
      ]
    }
  ]
}

# JSON output (selection: --mux/--value)
$ aletheia mux-query --dbc vehicle.dbc 0x100 --mux Mode --value 5 --json
{
  "message_id": 256,
  "message_name": "EngineCmd",
  "multiplexor": "Mode",
  "value": 5,
  "signals": ["Diag_FaultCode", "Diag_FaultData"]
}

# Non-multiplexed message
$ aletheia mux-query --dbc vehicle.dbc 0x200
Message 0x200 EngineStatus (DLC 8)

  Not multiplexed: all 4 signals are always present.
~~~

---

## template

Write a blank Excel workbook to fill in with a DBC and checks, the first step of the spreadsheet route.

~~~
aletheia template PATH
~~~

**Arguments**:

| Argument | Required | Description |
|----------|----------|-------------|
| `PATH` | yes | .xlsx file to create |

The workbook has three sheets, **DBC**, **Checks** and **When-Then**, each with its header row in bold; the columns are the ones the Excel loader reads ([Interface Guide](INTERFACES.md#excel-loader)). Filled in, it is the workbook `check --excel` takes. A path that already exists is refused and left as it was, and so is a path whose directory does not exist: both exit 2. The command needs the `[excel]` extra (`pip install 'aletheia[excel]'`); without it the error names that install.

**Text output**:
~~~
$ aletheia template checks.xlsx
Template written to checks.xlsx
~~~

---

## Common Options

Error frames and remote frames are skipped by default. Frame data is normalized to match the DLC byte count (padded or truncated as needed).

`aletheia check` reads the log strictly. A line the log library cannot read ends the run with `Error: a frame the log library cannot read: <the library's words>` and exit code 2, since a frame left out could hide a failed check. A log cut short ends the run the same way, before any frame is checked, where its format shows the cut, compressed or not: a text log (`.asc`, `.csv`, `.log`, `.trc`) whose last line has no line end, or a `.blf` log whose size is not the size its header records. A whole text log that lacks its last line end is refused too, since nothing tells it from a cut one: end its last line to read it. A compressed log whose compressed bytes are cut ends the run the same way, and so does a `.blf` log the log library cannot read. A `.blf` log whose objects do not chain from its header to its end ends the run with `Error: the objects of <path> break at byte <n>: the log may be damaged`, n counted in the decompressed bytes of a compressed log. Damage that leaves the log well formed, such as a changed digit in a text log, is not seen.

A log that gives no frame ends the run with `Error: the log <path> gives no frame to check` and exit code 2, since a stream of no frame decides nothing about the vehicle.

### DBC Sources

- `.dbc` — standard Vector DBC file (parsed by the verified Agda DBC text parser)
- `.xlsx` — Excel workbook with a DBC sheet (see [Interface Guide](INTERFACES.md#excel-loader))

### Check Sources

- `.yaml` — YAML check definitions (see [Interface Guide](INTERFACES.md#yaml-loader))
- `.xlsx` — Excel workbook with Checks and When-Then sheets (see [Interface Guide](INTERFACES.md#excel-loader))

---

## Other-language CLIs (C++ and Go)

The C++ and Go bindings ship the **same subcommand surface** as a thin host
binary over their client — `validate`, `extract`, `signals`, `format-dbc`,
`mux-query`, `template` — with the JSON output shapes of the Python CLI and its
exit code on every input the parity contract in `docs/CLI_SCENARIOS.yaml` pins.
Outside it some flag spellings are read differently, so the exit code can
differ: the C++ tool takes `--json` and `--extended` on `validate`, `signals`
and `format-dbc` alike; an inline value on a flag that takes none
(`--json=false`) turns the flag on in the C++ tool, sets it in the Go tool and
is refused by the Python tool; the Go tool takes a flag written with one dash;
the Python tool takes an unambiguous abbreviation of a flag. Two scope
differences from the Python CLI above:

- **`check` is not yet available** in the C++/Go CLIs: it needs a verified
  CAN-log reader (a Phase 6 item). Use the Python CLI for log-file checking.
- **`--dbc` reads `.dbc` text** (the verified Agda text parser);
  canonical-JSON and `.xlsx` DBC inputs remain Python-only for now.

Both take `libaletheia-ffi.so` from `$ALETHEIA_LIB` first, an empty value
counting as unset. The Go tool loads a set value as given and fails when it
names no library; with none set, it searches the build directory and then
`/usr/local/lib`. The C++ tool passes over a value that names no file and
searches the build directories the rest of the C++ binding searches and
nothing else, so that it and the value renderer always load the same library. Flags may appear before or
after positionals, and a bare `--` ends them: every token after it is a
positional, as in the Python CLI. A positional a subcommand does not take is
refused with exit code 2, naming it. A report that cannot be written, to a full
device, a closed standard output, a pipe whose reader is gone or past a
file-size limit, exits 2 with `writing the report: <the system's message>`, in
all three CLIs.

**C++** — the `aletheia-cli` binary:

~~~bash
cmake -S cpp -B cpp/build && cmake --build cpp/build --target aletheia-cli
ALETHEIA_LIB=build/libaletheia-ffi.so cpp/build/aletheia-cli validate --dbc examples/demo/vehicle.dbc
~~~

**Go** — the `cmd/aletheia` package:

~~~bash
go run ./cmd/aletheia signals --dbc ../examples/demo/vehicle.dbc
# or build a standalone binary: go build -o aletheia-cli ./cmd/aletheia
# cmd/aletheia is a module of its own in the go/ workspace, so both run from go/
~~~

A release tags the command line too, so it installs at a release's version
without a clone:

~~~bash
go install github.com/Jaetan/aletheia/go/cmd/aletheia@latest
source /opt/aletheia/env.sh   # the .deb/.rpm's; a release bundle's env.sh does the same
aletheia validate --dbc vehicle.dbc
~~~

`go install` builds the command line alone, not the verified kernel it runs on:
the program opens `libaletheia-ffi.so` when it starts, from `$ALETHEIA_LIB`,
else a `build/` directory seen from the working directory, else
`/usr/local/lib`, so the kernel comes from a release, the bundle or its
`.deb`/`.rpm` (installed under `/opt/aletheia`, whose `env.sh` sets
`ALETHEIA_LIB`). The binding reaches the kernel through cgo, so the build needs
a C compiler: without one, Go builds a program whose every command but
`template` refuses with `ffi backend requires cgo on linux; build with CGO_ENABLED=1`. The binary is
named `aletheia` and lands in `$(go env GOPATH)/bin`; the Python package's
command has the same name, and the one earlier on `PATH` runs.

The **Rust** binding ships a typed client library but no CLI yet (a Phase 6
item) — see the [Rust API Guide](RUST_API.md).

---

## See Also

- **[Interface Guide](INTERFACES.md)** — Check API, YAML, Excel loader reference
- **[Python API Guide](PYTHON_API.md)** — Full DSL and AletheiaClient reference
- **[C++ API Guide](CPP_API.md)** / **[Go API Guide](GO_API.md)** — client + CLI references
- **[Rust API Guide](RUST_API.md)** — typed client + async reference (client-only; no CLI yet)
- **[Quick Start](../guides/QUICKSTART.md)** — 5-minute tutorial
