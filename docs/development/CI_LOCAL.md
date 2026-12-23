# Local CI: offline gate enforcement and `act` Docker pairing

Aletheia's CI architecture is **local-first**: the full correctness sweep runs
on dev machines via the pre-push hook, while `.github/workflows/` is reserved
for push-time-unique gates that have no offline equivalent (action-pin
verification, workflow-permissions hygiene, dependabot scans). This document
explains the two pieces and how they fit together.

The architecture is motivated by the limited GitHub Actions monthly allotment
on private repositories. By moving correctness validation offline, the
repository can absorb most pre-push iteration cost without consuming GHA
minutes.

## Architecture at a glance

| Layer | Lives in | Triggered by | Coverage |
|---|---|---|---|
| Pre-commit gate | `tools/run_ci.py --fast` + `tools/iwyu.py --check --wait-lock` (via pre-commit hook) | `git commit` | The compile-free FAST tier on the staged content and the IWYU `.agdai`-reader scan (named + wildcard) on staged `.agda` files, each whatever the other answered; blocks on any failure or finding |
| Offline correctness sweep | `tools/run_ci.py` (via pre-push hook) | `git push` | **The always-on gate sweep** — Agda gates (the proof/invariant/erasure/fidelity/export checks fold into one `cabal run shake` call; build is a separate prereq; + the IWYU gate + its self-test on branch-modified files), offline enforcers, binding tests, lints, GHA meta-checks (+ 4 opt-in lanes) |
| Push-time meta-gates | `.github/workflows/*.yml` | `git push origin <branch>` to GitHub | Action-pin / workflow-permissions / actionlint — verifies the GHA infrastructure itself |
| Local GHA-replay | `act` + `.actrc` | manual `act <event>` | Run the GHA workflows offline before push to catch breakage before consuming Actions minutes |

The pre-push hook (installed by `tools/install_hooks.py`) is the principal
correctness gate; the GHA workflows are intentionally narrow.

## Pre-commit hook (blocking) — `tools/run_ci.py --fast` + `tools/iwyu.py --check`

The hook first runs the compile-free FAST tier of the sweep on the staged
content (unstaged and untracked changes are stashed for the duration and
restored after) and refuses the commit on any failure.  It then runs the
single scope-aware `.agdai` IWYU tool against staged `.agda` files under
`src/`, whatever the FAST tier answered, so one refusal reports both.  Any finding (dead / redundant / narrowable / unresolved import)
refuses the commit, and so does a run that never reached a verdict: a
non-zero exit with no report is reported as a check the hook did not get,
with the tool's own output above it, never as findings.  The tool is run
with `--wait-lock`, so a commit made while another Agda tool holds the
agda-tree lock (a proof sweep, another IWYU run) waits for it, saying so
with the holder's pid, rather than being refused or waved through.

It is not sub-second (it warm-loads the staged files to refresh their
`.agdai` interfaces), so it runs only when `.agda` files are staged.  The
reader reads interfaces directly — no recompile-confirm — and its
verdicts are validated by the synthetic fixture matrix
(`tools/iwyu.py --self-test`), so there is no false-positive ignore list
to maintain.  The same gate runs blocking at pre-push.

## Offline correctness sweep — `tools/run_ci.py`

Documented in [`tools/run_ci.py`](../../tools/run_ci.py). Both sanitizer
ctest lanes are among the always-on steps, not opt-in: an opt-in sanitizer
lane can let a defect — UB, as in `Rational::from_double`, or a read of a
returned frame, as in the serializer depth-bound test — ship undetected. The
IWYU gate + its self-test is the dead-import gate.
Every step runs unless a step it needs did not pass: a step names, as its
needs, the build or the earlier steps of its lane whose output it reads, and a
step not run is printed with the step it needed, live, in the log and in the
summary, which counts the steps passed, failed and not run.  Inside a step the
tools go on past a failure too: Shake with `--keep-going`, cargo with
`--keep-going` or `--no-fail-fast`, the Go steps over every module.
Plus 4 opt-in lanes (reproducible build, stability bench, mutation
testing, coverage floors) that can be enabled individually via CLI flags or env vars,
or all at once via `--full`.  Logs to `ci-<branch>-<timestamp>.log` in the
records directory, which lies beside the checkout, or at the absolute path
`ALETHEIA_CI_OUTPUT` names when it is set (a relative path, or one inside the
checkout, is refused with exit 2); `python/.venv/bin/python -m tools._records` prints it.  A probe run
keeps its record in `probes/<the checkout's directory name>` there, the folder
`python/.venv/bin/python -m tools._records probes` prints, so checkouts of
distinct directory names sharing the directory keep apart records ([`probes/README.md`](../../probes/README.md)).  The log's
header records a
digest of the build sources the sweep observed (the Agda sources, the build
program, `Shakefile.hs` and `shake/`, the Haskell shim and the library file,
keyed by git's own blob ids, so a checkout that rewrites every mtime leaves it
unchanged), and the summary re-measures it: a sweep whose build sources moved
while it ran fails rather than vouch for a tree no step is known to have
observed.  A passed log is the falsifiable evidence behind a "gates clean"
claim, and `tools/check_gate_claim.py` reads it by that digest.  A `--fast`
sweep, or a `--lanes` sweep of some lanes, runs a subset and records no
digest.  The header and the summary also carry the tree of the tracked content
the sweep saw, the record a push asks for
([§ Pushing](#pushing-sweep-first-then-connect)).

Each step writes its output to `<log>.steps/<step>.log` as it runs, `<log>`
being the log's path without `.log`.  The sweep's standard error shows each
step as it starts and as it ends, as its reports pass a new quarter of the count
they carry, short of that count's whole, a report at the whole starting the
count again, and the last lines of a failed step's output; the log holds each
step's whole output with its duration and outcome, written once the lanes end,
the build's before they start and the staleness gate's as it ends.  A step
reports its progress in its own output, on the lines
[`tools/_ci_progress.py`](../../tools/_ci_progress.py) declares for it: the
count its tool prints or the line it prints per item done (a module checked, a
test, a mutant), or the `progress: k/n` line our tools print through
[`tools/_progress.py`](../../tools/_progress.py); a step whose tool prints
neither declares none.  A
watchdog stops and fails a step that goes its allowance without a report, the
allowance being five times the longest stretch measured without one and never
under the floor that file names; a step declaring reports that passes and made
none past `UNREPORTED_FOR` ([`tools/_watchdog.py`](../../tools/_watchdog.py))
fails too.  The command a step runs has `PYTHONUNBUFFERED` set, which each
Python program it starts inherits unless given an environment of its own, so
each line they print reaches the watchdog as it is printed, not a pipe's block
at a time.  `progress.json` in the steps directory records, per step, its run
time, its reports and its longest stretch without one, which the allowances
are set from.  On GitHub every job that checks out the tree runs each step's
script through [`tools/watch_step.py`](../../tools/watch_step.py), its shell,
under the same watchdog: [`tools/_workflow_steps.py`](../../tools/_workflow_steps.py)
declares each step it watches, with its progress, and exempts each step only
GitHub runs (a tool's install, a cache, the runner's setup, a release's
packaging, signing or publishing, a tally of the jobs it needs, or the printing
of what the job found), and refuses a step it names in neither.
Every step of the sweep runs in a process group of its own under a guard that
interrupts its command when the sweep is interrupted or dies, however it dies,
and kills what is left once the command has ended or the guard's grace has
passed, so an ended sweep leaves no build holding Shake's lock past that grace.
A process a sweep step's command leaves in its group once it exits, holding the
step's output, is stopped by the watchdog's stall alone.

### The build prerequisite and the staleness gate

The sweep's first step builds `libaletheia-ffi.so` with a plain
`cabal run shake -- build`.  Whether the staleness gate
(`tools/check_build_incremental.py`) runs as a step of its own, alone after
every lane since it relinks the `.so`, depends on
`--build-staleness {auto,always,never}` (default `auto`); a staleness failure
stops no step reading the `.so` the plain build made:

- **`auto`** — run the staleness gate when the diff vs the local `main` touches
  a build-graph file (`Shakefile.hs`, `shake/`, `shake.cabal`,
  `aletheia.agda-lib`, `haskell-shim/`, `tools/check_build_incremental.py`,
  `tools/_warm.py`).  Fails **safe**: if the diff can't be computed (e.g. no
  local `main` ref) the gate runs rather than silently skip a safety check.  A
  code-only branch thus skips the ~260s of staleness relinks; a branch that
  touches the build graph pays for them.
- **`always`** — always run the staleness gate.  The `push:main` CI job uses this
  (`pr-full-ci.yml` passes `--build-staleness=always` on `push`), re-verifying
  the no-stale-`.so` invariant on every landing.
- **`never`** — never run it.

The staleness gate is a *behavioral* regression test that the honest dependency
graph (see [BUILDING.md → Incremental Builds](BUILDING.md#incremental-builds))
stays correct.  It mutates real runtime string literals in two structurally
distant modules and the ABI version in the C header, whose observable is what
`aletheia_abi_version()` answers, rebuilds, and checks five properties:

1. **Never stale** — an edit to a runtime literal must REACH the `.so` (and a
   revert must too).  This is the failure the old `rm -rf` sledgehammer masked by
   always full-rebuilding.
2. **Incremental** — a no-op build must NOT relink the `.so` (its mtime stays
   put).  A regression back to the sledgehammer would pass property 1 but fail
   here.
3. **A compiler move rebuilds** — with a stand-in GHC or C compiler first on the
   search path, reporting another version, a build must run the library's rule
   again.  The C compiler's stand-in marks each object it makes of the shim's C,
   and the marks must reach the `.so`, the stand-in kernel being rebuilt too; it
   moves twice at one path, as a package upgrade moves it.  A build on the real
   compiler follows each compiler's moves.
4. **A stale sibling build is never copied** — the edits are built beside
   another optimization level's library, which the build must not copy.
5. **The same sources build the same library** — the run ends on its baseline
   `.so` byte for byte.  The foreign library compiles with
   `-fobject-determinism`, and `check-install-freshness` compares a deployed copy
   with `build/` by build-id, so a rebuild of the same sources must not move it.

Every edited source is restored on exit, on SIGINT and on SIGTERM.  SIGKILL
bypasses that and leaves the run's marker in the two sources.  The build runs
in a process group of its own under a guard that interrupts it when the gate
dies, however it dies, so a killed run leaves no build behind.  The marker
names the run that wrote it, so the next gate run refuses before it builds and
says which run was interrupted, whether it still lives, and the edit that
restores the file; it also refuses while a build holds Shake's lock, naming
that process.  The gate holds the repo-wide Agda lock for its whole body, so a
second run started over a first reports the lock as held instead of capturing
the first run's edit as its own original.

The IWYU gate (`tools/iwyu.py --check --diff`) runs on the set
of `.agda` files modified vs `main` (`git diff main...HEAD -- src/`; empty
diff ⇒ no-op).  In one warm process it judges BOTH named imports
(`using`/`renaming` → DEAD/UNRESOLVED) and wildcard `open import M`
(DEAD / REDUNDANT / NARROWABLE) via the scope-aware `.agdai` reader, and
fails on any finding (UNRESOLVED is surfaced, never silently passed).
Its self-test (`tools/iwyu.py --self-test`) validates that reader against the
synthetic fixture matrix (its correctness gate, replacing the retired
recompile oracle).  Neither recompiles; the gate reads interfaces directly
and runs on every scoped file (no file-count skip).  Cross-file deadness (a name made dead by an
edit in an UNCHANGED file) is caught by the periodic whole-tree
(`--all`) run.

Install both hooks (pre-commit + pre-push):

~~~bash
python/.venv/bin/python -m tools.install_hooks
~~~

Idempotent (safe to re-run; preserves any existing hooks by backing them
up).  After install, every `git commit` runs the FAST tier and the IWYU
gate on the staged content, and every `git push` asks for a passing full
sweep of the pushed tree, running the sweep when none is on record; all of
it blocking.
Bypass either hook with `--no-verify`:

~~~bash
git commit --no-verify   # skip the pre-commit FAST tier + IWYU gate
git push   --no-verify   # skip pre-push CI sweep (for incident response)
~~~

### Opt-in lanes

Each opt-in lane has a CLI flag, an env-var fallback, and a paired
`--no-<lane>` to subtract from `--full`:

| Flag | Env var | Cost | Coverage |
|---|---|---|---|
| `--repro` | `ALETHEIA_REPRO_CHECK=1` | ~10 min | Two-clean-build sha256 verification |
| `--stability` | `ALETHEIA_STABILITY_CHECK=1` | ~5 min | Long-run leak detection across 3 bindings + GHC RTS heap profile |
| `--mutation` | `ALETHEIA_MUTATION_CHECK=1` | ~30 min - 2 hrs | Per-binding mutation testing — mutmut / gremlins / Mull / cargo-mutants |
| `--coverage` | `ALETHEIA_COVERAGE_CHECK=1` | ~3 min | Per-binding coverage floors — coverage.py / `go test -cover` / llvm-cov / cargo-llvm-cov |

Precedence: **CLI flag > env var > default-off**.  `--full` enables every
opt-in lane; `--no-<lane>` always wins (e.g. `--full --no-mutation` runs
everything except mutation testing).

~~~bash
# Always-on steps only (default; incl. both sanitizer ctest lanes)
python/.venv/bin/python -m tools.run_ci

# Two specific opt-in lanes
python/.venv/bin/python -m tools.run_ci --stability --repro

# All opt-in lanes (~55-115 min on warm host)
python/.venv/bin/python -m tools.run_ci --full

# All opt-ins except mutation (skip the 30-minute lane during iteration)
python/.venv/bin/python -m tools.run_ci --full --no-mutation

# Legacy env-var trigger (still supported for back-compat)
ALETHEIA_REPRO_CHECK=1 python/.venv/bin/python -m tools.run_ci
~~~

The mutation lane is most expensive and is per-PR not per-commit; the
other three are per-push-friendly when developers want extra coverage.

### Installing dev tools

The always-on sweep needs no extra tooling beyond what `cabal run shake --
build` already requires and the Clang 23 toolchain, whose `libclang1-23`
package holds the libclang the reply-place gate loads
([BUILDING.md → System libraries](BUILDING.md#system-libraries)).  The
opt-in lanes need additional installs.

**UBSan and ASan ctest (always-on, no flag)** — need `clang` for the
`-fsanitize-ignorelist=` flag (which g++ doesn't support).  Most distros'
default `clang` package is sufficient; verify with `clang --version`.  No
extra install if you already use `tools/run_ci.py` for the mutation lane
(the supported clang-23 covers sanitizers too; older clang also works here).
Each lane owns its own build tree, `build-ubsan` and `build-asan`, because
sanitizer flags are not safe to mix in one archive, and each runs the whole
ctest battery.  The ASan lane asks for stack-use-after-return detection by
name, which is the class it reads that nothing else does; its entries that
load `libaletheia-ffi.so` run uninstrumented kernel code, so what it reports
about them concerns this repository's own sources
([CGO_NOTES](../architecture/CGO_NOTES.md#addresssanitizer-asan)).
Both lanes are always-on, not opt-in; if clang is absent the step fails
loudly rather than silently skipping — install clang or run the sweep on a
host that has it.

**Reproducible build lane (`--repro`)** — no extra tools (the gate builds
over what the tree holds, then twice from clean, and requires the three
libraries' sha256 to be one).  Its clean builds delete the `.so`, so the sweep
runs it alone after every lane.

**Stability bench lane (`--stability`)** — needs Python `psutil` (already
in the project's `[dev]` extras) for the Python harness; Go and C++
harnesses use stdlib facilities only.  Install via:

~~~bash
cd python && .venv/bin/pip install -e '.[dev,mutation]'
~~~

**Mutation lane (`--mutation`)** — needs four tools (one per binding).
See [`docs/operations/MUTATION.md`](../operations/MUTATION.md) for the
full procedure including baseline-management; quick install:

~~~bash
# Python: mutmut (~250 KB, pip-installable into the venv)
# The commit hook holds the venv to [mutation]'s pin as it does [dev]'s.
cd python && .venv/bin/pip install -e '.[dev,mutation]'

# Go: gremlins at the version docs/MUTATION_BENCH.yaml pins; the runner refuses
# any other (a Go module; lands in ~/go/bin).
# AGENTS.md names go-mutesting; gremlins substitutes for the same intent
# because zimmski's repo is unmaintained since 2021 (panics on Go 1.26).
go install github.com/go-gremlins/gremlins/cmd/gremlins@v0.10.0

# C++: Mull 0.34.1 built from source against system LLVM-23 by
# tools/build_mull.sh (no prebuilt deb ships past LLVM 15, and Mull itself
# stops at LLVM 22, so the script carries the patch).  The procedure, apt deps
# included, is in docs/operations/MUTATION.md § C++.

# Rust: cargo-mutants at the version docs/MUTATION_BENCH.yaml pins, which the
# runner refuses at any other.
cargo install cargo-mutants --version 27.1.0 --locked

# Verify all four are discoverable
which mutmut gremlins mull-runner-23 cargo-mutants  # mutmut is in python/.venv/bin/
~~~

**Coverage lane (`--coverage`)** — coverage.py comes with the `[dev]` extras
and Go's tool with Go; the other two are `llvm-profdata-23` and `llvm-cov-23`,
which the clang-23 package carries, and `cargo-llvm-cov` at the version
`docs/COVERAGE_BENCH.yaml` pins, which the runner refuses at any other:

~~~bash
rustup component add llvm-tools-preview
cargo install cargo-llvm-cov --version 0.8.7 --locked
~~~

See [`docs/operations/COVERAGE.md`](../operations/COVERAGE.md) for what each
tool measures and how the record is re-taken.

Each tool's absence is detected by the mutation runner and surfaces
as a precise error in the per-binding JSON report; the orchestrator marks
the lane as failed but doesn't crash, so a partial install (e.g.
mutmut+gremlins without Mull) still gets you the other bindings' reports.

## Push-time meta-gates — `.github/workflows/`

The workflows in `.github/workflows/` only run gates that have no offline
equivalent or that need GHA's own infrastructure to be validated:

- Workflow YAML lint (actionlint) — verifies the workflow files themselves.
- Action-pin enforcement — every `uses: org/repo@<ref>` must reference a
  full SHA, not a moving tag.
- Workflow-permissions hygiene — minimal `permissions:` scope per workflow.
- Dependabot scans — pull-request-gated; runs on dependabot's own schedule.

These workflows DO NOT duplicate the correctness sweep from `tools/run_ci.py`.
External-contributor PRs from forks that don't have the pre-push hook
installed are gated only by the meta-gates plus repository review. For
high-stakes external PRs, run `tools/run_ci.py` locally on the merged branch
before merging.

## Local GHA-replay — `act`

[`act`](https://github.com/nektos/act) executes `.github/workflows/*.yml`
locally against Docker-backed runners. Use it to validate workflow changes
before pushing — catches workflow YAML errors, missing dependencies, and
permissions issues without consuming Actions minutes.

### Install

~~~bash
# Linux / WSL
curl -fsSL https://raw.githubusercontent.com/nektos/act/master/install.sh | sudo bash

# macOS
brew install act

# Verify
act --version
~~~

`act` requires Docker; verify with `docker run --rm hello-world`.

### Configuration

`/home/nicolas/dev/agda/aletheia/.actrc` (committed) pins the runner image
and architecture:

~~~
-P ubuntu-latest=catthehacker/ubuntu:act-latest
--container-architecture linux/amd64
~~~

The `catthehacker/ubuntu:act-latest` image (~5 GB) is the act project's
curated "medium" image — includes most common build tools without the
overhead of the "full" 18-GB image.

### Usage

~~~bash
# Replay a push event on the current branch
act push

# Replay a pull_request event
act pull_request

# List workflows that would run
act -l

# Dry-run (verify YAML without executing)
act --dryrun

# Specific workflow + job
act -W .github/workflows/lint-actions.yml -j actionlint
~~~

First run downloads the runner image (~5 GB); subsequent runs reuse it.

### When to run `act`

Run `act` after editing any file under `.github/workflows/` and before
pushing. The pre-push hook (`tools/run_ci.py`) does NOT invoke `act`
automatically because `act` requires Docker, which not every dev environment
provides; treat `act` as an opt-in workflow-development tool.

For a CI-style local replay, run both:

~~~bash
python/.venv/bin/python -m tools.run_ci  # correctness gates (the always-on sweep)
act push                                 # GHA meta-gates (workflows, ~1-2 min)
~~~

## Troubleshooting

### `act` fails with "image not found"

Pull the image manually:

~~~bash
docker pull catthehacker/ubuntu:act-latest
~~~

### `act` runs but a step fails with "command not found"

The `catthehacker/ubuntu:act-latest` image includes most build tools but not
all. If a workflow needs a tool not in the image (e.g., `agda`), it must
install it explicitly via `apt-get install` or similar. Workflows that
require `agda` / `cabal` should not be added to push-time CI — those are
correctness concerns covered by the offline sweep.

### Apple Silicon: workflows hang or behave oddly

Verify `--container-architecture linux/amd64` is in `.actrc`. Without it,
`act` invokes ARM-native runner images, which may have subtle differences
from GHA's amd64 runners.

### Pushing: sweep first, then connect

git connects to the remote before it runs the pre-push hook, so a sweep run
inside the hook holds that connection idle for the whole sweep, and a
connection that dies idle hangs the push after `Total N (delta M)`.  Sweep
before pushing instead:

~~~bash
python/.venv/bin/python -m tools.run_ci --parallel   # records the tree it swept
git commit -a ...                                     # commit everything it saw
python/.venv/bin/python -m tools.sweep_evidence HEAD  # names the log vouching for HEAD
git push
~~~

A full sweep writes the tree of the tracked content it saw (git's id for it,
the tree committing all of it makes) into its log's header, and again into
its summary after measuring it a second time.  The hook asks
`tools/sweep_evidence.py` whether the commit each pushed ref names has a
passing full sweep of its exact tree on record, and allows the push at once
when it has.  A sweep records no tree when it is a subset (`--fast` or
`--lanes`), when the tree moved while it ran, or, under CI, when it runs
beside an untracked file git does not ignore.  Outside CI, a run beside such a
file stops before its first step and names each one, since the gates that
read git's list of files would pass over it.  When no record exists the hook runs the sweep
itself, then asks again, so a sweep of a working tree other than the pushed
one allows nothing.

To push without any sweep (a doc-only fix that touches no gate), bypass:

~~~bash
git push --no-verify
~~~

Only bypass when you understand why — the hook is the principal correctness
gate. The gate-claim-integrity enforcer (`tools/check_gate_claim.py`) still
refuses a commit whose message asserts "all gates clean" over build sources no
passed sweep recorded, even if the pre-push hook didn't run.

## See also

- [`tools/run_ci.py`](../../tools/run_ci.py) — offline correctness orchestrator (Phase 3).
- [`tools/install_hooks.py`](../../tools/install_hooks.py) — pre-commit + pre-push hook installer.
- [`tools/iwyu.py`](../../tools/iwyu.py) — the single IWYU tool: `--check` (named + wildcard gate), `--apply` (wildcard narrow/remove), `--self-test` (fixture matrix); `--wait-lock` queues behind a running Agda tool. Pre-commit gate + pre-push gate.
- [`tools/_iwyu.py`](../../tools/_iwyu.py) — its engine (internal): the `.agdai` reader driver + both analyses.
- [`tools/agda-iwyu-reader/`](../../tools/agda-iwyu-reader/) — the Haskell reader (links the prebuilt Agda from the cabal store) + its `test/` fixture matrix.
- [`tools/check_changelog.py`](../../tools/check_changelog.py): the CHANGELOG entry a changed public-surface record owes, a correction held to adding no entry, no probe of the project named, the `[Unreleased]` section's headers, and a release preparation's cut from its base; it refuses no commit subject, the title being the one held.
- [`tools/commit_subjects.py`](../../tools/commit_subjects.py) — the closed commit-subject vocabulary (`type(scope)!: text`), the table of the CHANGELOG entries subjects owe, the release preparation's subject and its version, and the shipped files a label must fit.
- [`tools/check_pr_title.py`](../../tools/check_pr_title.py): a pull request's title held to that vocabulary and table, to the release its branch prepares, and to the breaking mark a changed C++ layout record needs, run by `.github/workflows/pr-title.yml`.
- [`tools/check_cpp_layout.py`](../../tools/check_cpp_layout.py): the C++ layout record, `docs/CPP_LAYOUT.yaml`, held to the public headers' roster and to the `SOVERSION` CMake installs the library under; `--write-roster` rewrites the list the C++ layout test measures.
- [`tools/check_gate_claim.py`](../../tools/check_gate_claim.py) — gate-claim integrity: a "gates clean" claim means a sweep observed the build sources the commit carries, read from the sweep's own record and never from a timestamp.
