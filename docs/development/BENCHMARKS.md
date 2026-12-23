# Aletheia Performance Benchmarks

Benchmarks across the Python, C++, Go and Rust bindings: what they measure, how to run them, the committed baselines and the canonical results.

## Canonical Results

Per-binding throughput in frames a second: the committed baseline set, `benchmarks/results/*_throughput_baseline.json`, measured 2026-10-20 on the host [Local baselines](#local-baselines) names. No lane's standard deviation exceeds 4.6% of its mean.

| Benchmark | C++ (fps) | Rust (fps) | Go (fps) | Python (fps) |
|---|---:|---:|---:|---:|
| CAN 2.0B: Stream LTL (2 props) | 311,324 | 309,134 | 299,301 | 174,636 |
| CAN 2.0B: Signal Extraction | 409,175 | 403,348 | 350,113 | 163,129 |
| CAN 2.0B: Frame Building | 117,258 | 118,859 | 108,090 | 67,122 |
| CAN-FD:   Stream LTL (3 props) | 167,567 | 161,825 | 154,451 | 107,112 |
| CAN-FD:   Signal Extraction | 29,112 | 29,079 | 27,901 | 20,280 |
| CAN-FD:   Frame Building | 31,045 | 30,960 | 29,647 | 24,153 |

The budgets are calibrated on the Intel Xeon 6975P-C, where every lane of every binding clears its bus: Python's CAN-FD signal extraction, the narrowest, at 10,938 frames a second against a saturated CAN-FD bus of the lanes' 64-byte frames, 10,139 (108%), and its frame building at 13,976 (138%). On GitHub's slowest runner classes Python's two CAN-FD lanes are a current limitation, and on the slowest, the AMD EPYC 7763, Go's CAN-FD signal extraction is too. Measured under GHC 9.12.2, the 7763 put Python's signal extraction at 7,411 frames a second (73%) and its frame building at 8,553 (84%), and Go's signal extraction at 10,124 in its worst of 5 runs (99.85%), 10,334 on average (102%); under GHC 9.8.4 the Xeon 8370C and 8573C put Python's extraction at 88% and 95%. The kernel is about 80% of Python's CAN-FD extraction cost, so closing the gap is kernel work.

Per-frame C++ latency on CAN 2.0B streaming has a median of 2.9 µs and a mean of 3.3 µs, from the committed latency baseline. Streaming does not retain what it accepts: the Python suite fails a session of 100,000 frames whose peak resident set grows by 32 MiB.

---

## Cross-Language Runner

[`benchmarks/run_all.sh`](../../benchmarks/run_all.sh) builds the C++, Go and Rust benchmark binaries itself, incrementally, runs one mode across the four bindings, writes `benchmarks/results/<binding>_<mode>.json` for each binding that ran, and prints the comparison from `benchmarks/compare.py`. A binary is never taken as found on disk: one that predates a kernel wire change fails to measure the current system.

Throughput reads `--frames` and `--runs`, latency reads `--frames` as its operation count and `--warmup`, and scaling reads `--runs` alone. The runner clears the mode's previous results, so a lane that skips or fails contributes nothing rather than its previous numbers, and before clearing them it refuses a zero or non-numeric count, a negative warmup, a mode it does not have, a flag the chosen mode does not read, and a Debug-configured `cpp/build`, for which it prints the reconfigure. A lane is skipped when what it needs is absent, the toolchain for Go and Rust and a configured `cpp/build` for C++; a lane whose build breaks with everything present is a failure. `ALETHEIA_BENCH_RESULTS_DIR` redirects the results directory.

~~~bash
# Prerequisites (one-time)
cabal run shake -- build                                                # libaletheia-ffi.so
source python/.venv/bin/activate && (cd python && pip install -e '.[dev,mutation]')  # Python binding
cmake -S cpp -B cpp/build -DCMAKE_C_COMPILER=clang-23 -DCMAKE_CXX_COMPILER=clang++-23  # configure C++ (Clang 23)
# `go` and `cargo` on PATH; the runner builds those benchmarks itself.

# Run throughput across all four bindings, 10,000 frames × 5 runs
./benchmarks/run_all.sh

# Other modes
./benchmarks/run_all.sh --bench latency --warmup 500
./benchmarks/run_all.sh --bench scaling
~~~

---

## Local baselines

`benchmarks/results/<binding>_<mode>_baseline.json`, one per binding and mode, is the committed measurement; the runner's own `<binding>_<mode>.json` beside it is ignored by git.

Measured on an Intel Core Ultra 9 285K of 24 cores under WSL2, with `clang++-23` at `-O3`; each file's `system` object records the runtime that measured it. A throughput baseline is 10 runs of 10,000 frames per lane, a latency baseline 10,000 timed operations per lane, and a scaling baseline the full sweep, five trace sizes where `--quick` runs four. A fresh report also records every flag its run read in its `parameters` object, the warmup and the scaling run count among them, and a C++ report names its compiler in `system`; the committed files carry both.

To read a fresh run against its baseline, run `cabal run shake -- build`, since a stale library measures the previous Agda core; run the mode with the counts the baseline records; and give `compare.py` the binding's fresh file and its baseline:

~~~bash
./benchmarks/run_all.sh --frames 10000 --runs 10
python/.venv/bin/python benchmarks/compare.py benchmarks/results/cpp_throughput*.json
~~~

Given a binding's fresh file and its baseline, `compare.py` prints per lane the current mean, the baseline mean, the delta and the current standard deviation, the report shape AGENTS.md asks for; given several bindings it prints them side by side, given several modes a table per mode, and two files that would share a column are refused rather than one replacing the other.

The delta is not a verdict on its own: the host runs the same lane at its baseline speed or at about half of it from one batch to the next with no code cause, so a fresh run is repeated and the faster batch read against the baseline, beside its standard deviation and the ±10% variance gate and 2% to 4% noise floor [AGENTS.md § Step 4](../../AGENTS.md#step-4-implement-and-verify) codifies.

---

## Per-Binding Benchmarks

### Python, in `python/benchmarks/`

Run as `python3 -m benchmarks.<name>` from `python/`. `throughput`, `latency` and `scaling` take the flags `benchmarks/SCHEMA.yaml` pins for their mode, as the binaries below do; scaling sweeps trace size, property count, property complexity, a DBC's messages, and one number's digits in a DBC text and in a JSON command. The other three are Python-only:

- `violations.py`, the enrichment overhead on `send_frame` and `_run_checks`, against a 256-entry extraction cache.
- `simplification.py`, throughput against trace length per LTL formula shape; a rate that falls away is an unbounded Rosu simplification tree. `--quick` reduces the iteration count.
- `sysinfo.py`, a short run with peak memory and Docker sizing.

### One binary each, for C++, Go and Rust

`cpp/build/benchmark`, `go/benchmarks/benchmark` and `rust/target/release/examples/benchmark` take a mode and the flags `benchmarks/SCHEMA.yaml` pins for it. `tools/check_bench_schema.py` drives all four bindings through all three modes with those flags on every CI run, so a renamed or dropped flag fails instead of falling back on a default, and reads the runner's latency lanes for every flag the schema pins, so no lane warms by its harness's own default.

~~~bash
./cpp/build/benchmark throughput --frames 10000 --runs 5 --json
./cpp/build/benchmark latency    --ops 5000 --json
./cpp/build/benchmark scaling    --runs 5 --quick --json
~~~

`--frames` reaches throughput alone: the binaries accept it on the other two modes, ignore it, and report the default they ran. The C++ binary also aborts unless compiled with `NDEBUG`, and its reports carry `system.build_type`.

### Shared micro-benchmarks, in `benchmarks/`

Narrow-scope tools, outside the cross-language run. The long-run stability harnesses are their own lane, [STABILITY.md](../operations/STABILITY.md).

- `response_overhead.{py,cpp,go}` with `response_overhead_ffi.c`, the JSON response boundary isolated from Agda work.
- `vec_construction.c`, constructing a `std::vector<std::byte>` on the C++ hot path.
- `profile_extraction.py`, a per-frame signal-extraction profile in Python.

---

## CI regression gate

`.github/workflows/benchmark.yml` runs in two legs on every pull request, and the chosen mode on demand through `workflow_dispatch`. No path filter skips it: each leg asks `tools/benchmark_scope.py` whether the diff can move a measurement (the kernel, a binding, the benchmark harness or its gate), and installs and measures only if it can.

The `load scaling` leg, a required check, runs the scaling suite's quick sweeps and fails when the bytes a binding's DBC load allocates outgrow the doublings of its input: over the `dbc_size` sweep's two doublings, 2,500 to 10,000 messages, and the two literal sweeps', one signal factor of 25,000 to 100,000 digits in a DBC text (`text_literal_length`) and as a JSON number in a `parseDBC` command (`json_literal_length`), the allocation may grow at most ×5.06 (×2.25 per doubling). A load's bytes are the difference of two reads of the kernel's `aletheia_allocated_bytes` around it, a count that repeats to within a few kilobytes from run to run; its time is printed beside them and not gated, the collector's share of it growing with the live heap and a hosted runner's timing varying from run to run. Each message names its own node as its sender, an additional sender, its signal's receiver and a comment's target, so the nodes and every kind of reference double with the messages. Measured: the message sweep grows ×2.04 to ×2.07 per doubling (the cross-message checks sort) and the digit sweeps ×1.98 to ×2.00 (×3.98 over the text sweep, ×3.92 over the JSON one), where a load allocating n log n throughout would grow ×2.18 at 2,500 messages, a JSON array parser that appends each element at the end grows the message sweep ×6.93 to ×7.01, and a literal fold that builds the whole number grows ×15.00 over the text sweep and ×15.10 over the JSON one.

The throughput leg runs the throughput suite, whose frames per second it prints and gates nothing on, and then counts each lane's cost. `tools/benchmark_instructions.py` runs each lane of each binding alone (`--lane K`) under valgrind's cachegrind at 100 and at 1,100 frames, and divides the difference of the two instruction totals by the 1,000 frames between them, so the process's start, the kernel's load and the lane's own setup cancel. `tools/benchmark_gate.py --bench instructions` then **fails the check if a lane's instructions per operation moved more than 5% from its count** in `benchmarks/instruction_counts.json`, either way: a slowdown past it is a regression, and a speedup past it would leave a count a later slowdown could pass under, so either one commits the counts its run measured. A lane or a binding either side lacks fails by name.

The same check holds each lane to its bus: it **fails if a lane's instructions per operation are over its budget** in `benchmarks/instruction_budgets.json`, the most the runner class the record was calibrated on executes at a saturated bus's frames a second, 9,009 for CAN 2.0B and 10,139 for CAN-FD. A lane's budget is its count times its worst run's frames a second on that class, over its bus's rate, both from the one run `tools/benchmark_budgets.py` calibrates the record from. A lane under its bus on that class is a noted limitation the record lists: the check reports it over its budget without failing, and fails once it is within it, so the record is recalibrated and gates it. The record calibrated on the Xeon 6975P-C notes none. A calibrating run with any other lane under its bus is refused, as is a run on a class the ranking in `tools/benchmark_budgets.py` lacks, which may be slower than every class it holds: the refusal names the run's worst Python CAN-FD signal extraction rate, the lane the classes are ranked by, and the class is placed in the ranking by it before the budgets are recalibrated.

Three runs of one tree on three runner classes, the GHC runtime's idle collector off, spread 20 lanes of 24 by under 0.1% and the widest, Go's CAN-FD signal extraction, by 1.76% with Go's scheduler on every processor of the runner. A counted run gives that scheduler one processor, since after a collection Go's background sweeper loops on a second one for as long as the machine's scheduling lets it. So the runner's speed, load and CPU class do not move the verdict, and a failed gate is not re-run. A count does rest on the toolchain: the workflow pins the exact Python the leg runs, and the tree the exact Go and Rust (`.go-version`, `rust-toolchain.toml`), beside the pinned clang and GHC, and the counts file records every tool's version with the image's valgrind and glibc. A run on another toolchain fails naming what moved, before any lane is compared, and the counts are refreshed and the budgets recalibrated in the change that moves it.

To refresh the counts, take the pull-request run's `benchmark-throughput-results` artifact and commit its `instructions.json` as `benchmarks/instruction_counts.json`, saying in the change why each lane that moved past the bound moved. To recalibrate the budgets, hand `python -m tools.benchmark_budgets` the throughput artifacts of the runs at hand, one `--results-dir` each: the run on the class the ranking puts slowest calibrates the record, the AMD EPYC 7763 first. A run on a class ranked slower than the record's, or on a class the ranking lacks, is noted in the check's log and on the pull request, for a recalibration from it, and fails nothing.

---

## Profiling

Profiling the Agda kernel belongs to the stability lane, whose recipe is in [STABILITY.md](../operations/STABILITY.md): that runner asks the GHC runtime for a heap profile itself, while a time profile needs a rebuild with `--enable-profiling`, every transitive Haskell dependency included. Linux `perf` covers the binding front-ends.
