# Mutation Testing: operations guide

Mutation testing runs across all four bindings.
The actual tools are: **Python** via `mutmut`, **Go** via `gremlins`
(substituted for the AGENTS.md cat 14(g)–named `go-mutesting`, which is
unmaintained; see § Per-binding sub-checks), **C++** via `Mull`, **Rust**
via `cargo-mutants`.  This doc
explains the threshold model, the per-binding sub-checks, the env-var
contract, the install procedure, and the forward-revert verification
protocol.

A finding survives a mutation when the test suite still passes after the
mutation operator transforms operational code (e.g. flips `<` to `<=`).
AGENTS.md cat 14(g): **"an unjustified survivor is a test gap"**.  The
mutation lane is a per-PR signal, not per-commit (cost is high: a sweep runs a
binding's suite once per mutant).

## Architecture

~~~
docs/MUTATION_BENCH.yaml           SSOT: per-binding tool, hot-path module list, baseline
tools/check_mutation_setup.py      Static gate (offline, ~1 sec)
tools/check_mutation_setup_lanes.py The static gate's lane checks: doc harnesses, Go mutators, C++ link form
tools/mutation_run.py              Dynamic runner (opt-in, ~30 min - 2 hours)
tools/mutation_scope.py            Whether a lane sweeps, asked before it installs a toolchain
tools/mutation_cpp.py              The C++ lane: Mull over the tree, in legs
tools/mutation_cpp_legs.py         The C++ lane's legs and stage variable
tools/mutation_cpp_config.py       The configuration a C++ leg is built and swept under, and its stamp
tools/mutation_cpp_slices.py       The C++ surface's partition into slices
tools/mutation_cpp_runs.py         What the C++ sweep spends on each file, and how far the recorded slice weights have drifted from it
tools/mutation_cpp_order.py        The order the C++ mutation binary runs its tests in: the costly ones last, held before each leg's runner
tools/mutation_routes.py           The C++ kill-route census
tools/mutation_cpp_pointer_calls.py The C++ census held to the pointer-call rule cpp/mull.yml states
tools/mutation_cpp_elements.py     The Elements report's shape, as the C++ census rules read it
tools/mutation_cpp_census.py       The C++ census held to the bool-call twin and the identifier shape, on every sweep
tools/mutation_ccache_evict.sh     The C++ lane's compiler cache cut to its run's working set before the save
tools/mutation_cpp_dry_run.py      A dry run of one C++ leg over the tree the lane built: the mutants a sweep of it would run
tools/build_mull.sh                Mull built from source against LLVM 23, with the patches in tools/mull/
tools/mutation_python.py           The Python lane's shards: which mutants each tests, and the proof they add up
tools/mutation_go.py               The Go lane's shards: which files each sweeps, and the proof they add up
tools/mutation_rust.py             The Rust lane: cargo-mutants in shards, over scratch copies of the tree
tools/mutation_report.py           The report and baseline shapes the lanes share
benchmarks/mutation/<short-sha>/   Per-commit JSON + raw tool logs (gitignored)
~~~

The static gate (`tools/check_mutation_setup.py`) runs always-on
(`check-mutation-setup`) in `tools/run_ci.py` and holds the invariants its
module docstring lists; among them, no lane's per-mutant run reaches its
binding's doc-example harness, which holds the documents to the binding and
costs its whole run once per mutant: the Go and Rust lanes skip theirs by
name, and the gate holds each skip to that test alone, the Go lane's to it and
the package's Example functions, the Rust lane's to it and the benchmark
program's tests, which build the example with a cargo of their own; the Rust
lane selects its targets with `--tests`, so cargo runs none of the doctests.  The dynamic runner is opt-in via `ALETHEIA_MUTATION_CHECK=1` or
`tools/run_ci.py --mutation`.

In CI the runner is invoked once per binding, in parallel lanes with their own
budgets, each told to skip the others (`ALETHEIA_MUTATION_SKIP_PYTHON` /
`_GO` / `_CPP` / `_RUST`), because the four tools cost wildly different amounts
and one job charges the slowest against a clock the others have already spent.  The
C++ lane is one leg per slice and a merge: a leg sweeps its slice of the
mutation tree (`ALETHEIA_MUTATION_CPP_STAGE=1` and so on), reports as the
binding `cpp-1` and so on, and judges no survivor, since it has read only its own
slice; the `mutation merge` job downloads every leg's reports and unions the
slices (`ALETHEIA_MUTATION_CPP_STAGE=merge`, the directory in
`ALETHEIA_MUTATION_CPP_LEGS`), which is where the C++ survivors meet the
baseline and the ledger. How the slices are cut, and what the merge refuses,
is below.  The Go lane is two shards and the same merge: a shard
(`ALETHEIA_MUTATION_GO_STAGE=1` or `2`) sweeps the package's files the
partition gives it, cut on their sizes in the tree, reports as the binding
`go-1` or `go-2` and judges no survivor; after its sweep it takes gremlins'
dry-run census of the whole package, and the merge
(`ALETHEIA_MUTATION_GO_STAGE=merge`, the directory in
`ALETHEIA_MUTATION_GO_SHARDS`) holds the shards to it file by file before
the Go survivors meet the baseline and the ledger (`tools/mutation_go.py`).
A whole Go sweep, which a local run makes, takes the same census after it and is
held to it here: the census runs the unmutated tests once more, so tests that
broke under a sweep are an error and never a sweep full of kills.
The Python lane is two shards and the same merge: every shard
(`ALETHEIA_MUTATION_PYTHON_STAGE=1` or `2`) makes every mutant and runs
mutmut's whole-suite runs, then tests the mutants the witness deals it from
the sorted names (`tools/mutation_witness.py
--shard`), reports as the binding `python-1` or `python-2` and judges no
survivor; it records the census it read and the mutants it judged, and the
merge (`ALETHEIA_MUTATION_PYTHON_STAGE=merge`, the directory in
`ALETHEIA_MUTATION_PYTHON_SHARDS`) holds the shards to one census of one
commit, each having judged exactly its deal, before their sums meet the
baseline (`tools/mutation_python.py`).  The merge refuses a leg whose reports are missing or
doubled, or whose summary records another commit.  The
`mutation testing` check the branch ruleset requires reports those lanes and
the merge: it passes only on the single result meaning every one of them
finished clean, and refuses every other, a job stopped at its limit
included.  Every job of every workflow has one limit, 25 minutes with every
cache empty (`python/tests/test_job_limits.py`), so a lane that nears it is cut
in more parts and its limit never rises.  Each run records its lanes' wall
times under `elapsed_s` in `summary.json`, and the merge records each leg's in
`cpp-legs.json` beside it, so a cut is made from a measurement.  Every lane
uploads its report directory as an artifact whatever ended it.

The long-running commands stream their output rather than having it captured:
a lane stopped at its limit would otherwise take its entire log with it, and
while it runs there would be no way to tell progress from a hang.

## Threshold model

What fails the lane:

- **Drift gate (exact, both ways)**: every figure a binding's baseline in
  `docs/MUTATION_BENCH.yaml` records is held equal to the run: the survivor
  count, `total_mutants` (the mutants the tool judged), `generated` where the
  tool puts mutants in buckets beyond killed, survived and timed out
  (gremlins' not covered and not viable, cargo-mutants' unviable),
  the not-covered count, the C++ kill routes, and every ledger row.  A run
  worse than the record, a new survivor or an unrecorded row, is a
  `regression`; a run better than it, a survivor gone, a recorded row the run
  no longer produces, or a surface that moved, is `stale` and fails too, so
  the change that improves the tree lowers the record in the same commit and
  the record never names a figure no run gives.  Either exits 1 with a JSON
  report naming what differs.
- **Hot path**: every file a binding's `hot_path` names must hold a mutant in
  the run, where the lane reports the files it mutated (C++ and Go).  A listed
  file no mutant reaches, because no suite the mutation build links reaches it
  or the tool drops its mutants, is surface the lane does not have, a
  regression.
- **Timeout ceiling**: a mutant the tool could not finish testing is
  neither killed nor survived, so a sweep whose timeouts hide survivors
  reports fewer of them than the tree has.  Where a binding's baseline
  records `timeout_ceiling`, a run past it fails the lane whatever its
  survivor count.  Every lane records 0, so a sweep in which a tool's cap
  fired is refused as a disturbed run and the mutant it ended is a hang to
  remove, never a cap to raise.  No test of any binding holds a thread or a
  timed wait, and no Go or Rust mutant can hang a run at all; a Python or C++
  mutant whose loop never ends is the one way left to reach a cap.  mutmut
  also files as a timeout a Python mutant's run that raised, which exits 255
  with nothing of it kept, so the lane starts mutmut through
  `tools/mutation_witness.py`.  Among the lane's artifacts, such a run's pytest
  output and traceback land in `python-witness/<mutant>.txt`, and a run that
  ended its process before returning (the kernel's runtime exiting, a signal,
  mutmut's own timeout) leaves `python-witness/<mutant>.running`, its output
  and a `started` line for each test it began, the last naming the test it
  was in.  mutmut's own log, `python.mutmut-debug.log` (a shard's
  `python-<n>.mutmut-debug.log`), gives each mutant's exit and how long it
  ran.  The witness tallies every mutant's run in
  `python-witness/witnessed-runs.log`, and the lane fails when a mutant
  mutmut ran is missing from it, so a mutmut that stops handing the witness
  its runs cannot switch it off unseen.  A mutant that hands the library an
  address through a C int keeps its low 32 bits, which still name the block
  wherever the block lies below 2^32, as an interpreter built without
  position independence places its heap, so a test there can pass on what
  crashes where the heap lies above.  Where the lane's own heap starts below
  2^32, it runs mutmut with `MALLOC_MMAP_THRESHOLD_=0` and
  `MALLOC_MMAP_MAX_=2147483647`, under which glibc's malloc places every
  block by mmap, above 4 GiB, and on every host a mutant's run whose heap
  starts below 2^32 as its tests end leaves `python-witness/<mutant>.heap`,
  which fails the lane.  The mutants mutmut ran are read from
  its `.meta` files, held first to the count its summary prints, so a reading
  that finds fewer fails rather than checking nothing.
- **Preflight (Python)**: a test that fails or skips in mutmut's copy of
  `python/` kills no mutant, and no count of the sweep shows it.  mutmut's
  first test run, its stats run, runs the lane's selection from the copy.  So
  the witness runs the same selection from `python/` before it, and compares
  the two.  Its pytest plugin writes each test's outcome to
  `python-witness/tree.outcomes` and `python-witness/copy.outcomes`.  A
  pytest session that a test starts in a process of its own writes its
  tests' outcomes to the same file.  mutmut gives its stats run `-x`, which
  stops it at the first failure, and pytest runs no test when it cannot
  import a module.  The plugin lifts both stops, so the record names every
  failure.  The witness then writes
  `python-witness/preflight.findings`, with a line for each test that fails
  in either run, skips in the copy alone or never runs there.  A run that
  saw no test, or exited other than 0, gets a line too.  A finding stops
  mutmut there, and the lane fails naming each line.  The lane also fails
  where the record is missing: a mutmut that stops calling the stats run
  the witness wraps then cannot switch the preflight off unseen.
- **Kill routes (C++, gated)**: Mull's SQLite report keeps each
  mutant's exit status and the test binary's output, and the runner reads
  from them what ended every run: a test's assertion, which Catch2's failure
  exit names where Mull kept none of the output (it keeps nothing of a stream
  holding a byte that is not UTF-8), the kernel ending the process, a check
  the standard library runs in the mutation build (the tree compiles under
  libstdc++'s debug mode, so a read past a container's end or an out-of-range
  subscript ends the run at that step, with its message), or a fault (an end
  none of those names).  A run ends at its first failing assertion (Catch2's
  `--abort`), which moves no route: a failing assertion is the test's kill
  whatever ends the process after it, and a run with none goes through the
  whole suite either way.  The order also decides what a sweep costs: a
  mutant pays for every test ahead of the one that kills it, so the tests
  whose cost is the input's, a DBC with one list past a size bound, text at the
  cap through the kernel or every broken copy of the kernel's replies, carry the
  `[costly]` tag and are the last units linked into the binary, and before a leg's runner starts the lane lists the
  binary (`--list-tests --order decl --reporter json`) and refuses one with a tagged test
  ahead of an untagged one, or with none (`tools/mutation_cpp_order.py`).
  Moving the size-bound and cap tests last took a local whole sweep's mutant time from 2690 s
  to 517 s and the median `excel.cpp` mutant from 6.15 s to 0.60 s, with
  every kill route and every ledger row where it was.  The counts land in
  `cpp-routes.json` beside `cpp.json`, and the lane holds them to the C++
  baseline's `kill_routes` route by route, which the pinned test order and
  the debug-mode checks make exact; a sweep with any timeout is refused by the
  ceiling before they are compared.  The mutants attributed to a check or a fault are the
  ones no test observes by behaviour: what each changes, a guard for most of them and the
  value an index is computed from for the rest, leads straight to an operation
  the language does not define.
- **The not-covered count (Go, gated)**: gremlins puts a mutant on a line no
  test executes in a bucket of its own, neither killed nor lived, and the Go
  baseline records the count as `not_covered`.  The lane fails on more of them,
  since that is a line that lost its test, and on fewer, until the change that
  wrote the test lowers the record.  gremlins' report among the lane's
  artifacts (`go-gremlins.json`, a shard's `go-gremlins-<n>.json`) names each
  one.  The coverage lane ([COVERAGE.md](COVERAGE.md)) is the same gap seen
  from the suite's side.
- **Mutants without a verdict (Go, gated)**: a mutant a `//nomutant` comment
  suppresses, one whose test run reached no verdict, on a signal among others,
  and a kill that did not repeat end the lane in an error that names each,
  whatever the record says.  No comment closes a survivor.
- **Mutants with no tests (Python, gated)**: mutmut's stats run records which
  tests reach each function, and each mutant then runs against those tests
  alone.  A mutant of a function that no test reaches gets the status
  `no tests`, neither killed nor survived.  The Python baseline records their
  count as `not_covered`, and the lane holds it both ways, as it holds the Go
  lane's.  The lane's log names each such mutant.  mutmut credits a test only
  with the functions that the test reaches in its own process.  A test that
  runs the code in a process it starts gets no credit.  So a function that
  only such a test reaches needs a test that reaches it in its own process.
- **The unobserved ledger (C++, gated)**: those kills are recorded in the C++
  baseline as `unobserved_ledger`, a row per mutator, repository-relative file,
  source-line text, route and refused invariant, with the count of mutants
  sharing the line.  The lane refuses a kill the ledger does not name, as it
  refuses an unrecorded survivor, and refuses a row the sweep no longer
  produces as a stale record, so a test that learned to observe one lowers
  the record in the change that wrote it.  The row is keyed on the
  line's text and not its number, and the refusal is recorded down to its
  invariant without the index and size the check printed, because those come
  from the test data.  `tools/check_mutation_setup.py` holds every row of both
  ledgers to a file and a line the tree still has, in the always-on sweep, so a
  rename or a reworded line surfaces in seconds rather than at the end of a
  mutation run.  The lane writes the same rows to `cpp-unobserved.json` beside the
  census and prints them in its log, so re-taking the ledger is a copy.
- **Pointer-call rule (C++, gated)**: a census of the whole tree, swept in one
  process or merged from the legs, that carries no `cxx_replace_pointer_call_null`
  mutant, or one on a line reading an exception's message through `.what()` or
  `->what()`, fails the lane whatever the record says
  (`tools/mutation_cpp_pointer_calls.py`).
- **First run (no gate)**: when the YAML baseline is `null`, the runner
  records the observed survivor count as informational and exits 0.  The
  next commit is expected to match this count; the
  `null → integer` transition happens via an explicit baseline-set commit
  (NOT by silent overwrite).

The gate is per-binding: a regression in one binding fails the lane even
if the others stay clean.  Each binding's tool reports survivor counts
independently.

## Per-binding sub-checks

| Binding | Tool | What it mutates (each binding's `hot_path` in `docs/MUTATION_BENCH.yaml`) |
|---|---|---|
| Python | `mutmut`, pinned in `docs/MUTATION_BENCH.yaml` | the files `[tool.mutmut] source_paths` names in `python/pyproject.toml`, the `hot_path`, which `tools/check_mutation_setup.py` holds to that list both ways |
| Go | `gremlins`, pinned in `docs/MUTATION_BENCH.yaml` | every file of the `go/aletheia` package a cgo build compiles, less the stringer outputs `go/.gremlins.yaml` holds out; the `hot_path` names the files cat 14(g) describes, and every file it names must hold a mutant |
| Rust | `cargo-mutants`, pinned in `docs/MUTATION_BENCH.yaml` | the files `rust/.cargo/mutants.toml` names, which the tool reads from the crate, the `hot_path`, which `tools/check_mutation_setup.py` holds to that list both ways; swept in scratch copies of the whole tree, because the suite includes the DBC corpus and the parity snapshots from above the crate at compile time |
| C++ | `Mull` 0.34.1 (LLVM 23, from source) | whatever the library and the test binary compile, less the held-out paths `cpp/mull.yml` names (vendored, system, `cpp/tests` and the test double under `cpp/src/detail`); every file the `hot_path` names must hold a mutant; the mutator set (`cxx_default`, the decrement, assignment, bitwise and negation groups, and the four call mutators) and what each class of mutant stands for are `cpp/mull.yml`; the build records each unit's command line so that Mull's junk detector can re-parse it, without which it drops every mutant of a unit it cannot parse |

Go's tool is **`gremlins`** (`github.com/go-gremlins/gremlins`):
zimmski/go-mutesting (last commit 2021) panics in a current Go's `go/types`
internals, and avito-tech/go-mutesting does not resolve a package of several
files.  `go/.gremlins.yaml` turns on the mutators gremlins ships off beside
its defaults, and turns its test selection off, so every mutant is put to the
package's whole suite; `docs/MUTATION_BENCH.yaml` records the substitution.

## Installation

The mutation lane is opt-in, and so are the Go, C++ and Rust tools it runs.
Its Python tool is not: the commit hook and every sweep hold the one venv to
the ranges of the `[mutation]` extra as they hold `[dev]`'s, so the venv
installs both.  Install once:

### Python: `mutmut`

~~~bash
cd python
.venv/bin/pip install -e '.[dev,mutation]'
.venv/bin/mutmut --version    # expect the version pyproject.toml pins
~~~

The `[mutation]` extras section in `pyproject.toml` pins mutmut to one exact
version, and that pin is the only place the version is written.  A range is
wrong here for a reason a range is right elsewhere: two mutmut releases in the
same major enumerate different mutant sets, so a contributor resolving to the
floor and CI resolving to the ceiling measure different populations, and the
survivor CI reports cannot be reproduced locally at all.  A baseline that is a
measured count cannot float its generator.  Bumping the pin is deliberate and
re-measures the Python row of `docs/MUTATION_BENCH.yaml`.

mutmut's operator table is fixed in the package and takes no configuration,
so what it cannot mutate is a refusal the lane carries whole: a `return`, a
`raise`, a condition that is a bare name or call, an f-string, a `for` or a
`with`, and any function under a decorator other than `staticmethod` or
`classmethod`, which it skips entire. A defect in one of those is one the
Python lane cannot see, and `tools/check_mutmut_operators.py`, which runs when
the mutmut pin moves, holds the pinned version to that list, so a release that
gains an operator re-opens the row rather than counting silently.

The lane's witness and its checks read these facts of mutmut's:

- The `mutant_name` parameter of `PytestRunner.run_tests`.
- The listing `collect_source_file_mutation_data`, which mutmut's run looks
  up as it runs and which gives each mutant with its file's data and its
  exit.  A shard's deal keeps every N-th mutant of it.
- The `.meta` files' `exit_code_by_key`.
- What its exits mean.
- The count its progress line prints.
- Where `log_to_file` writes.
- The test runner's `run_stats`, which the fork server's stats run asks and
  the witness wraps with its preflight.
- Exit 1, which stops the sweep where the stats run answers 1, as the
  preflight's wrapper does on a finding.
- The words `run_stats` hands pytest, which less `-x` are the words of the
  preflight's run from `python/`.
- The lines its `results` command prints, `    <mutant>: <status>` for each
  mutant not killed.

`tools/check_mutmut_witness.py`, which runs when the pin, the gate, the
witness, the Python lane module or the lane runner moves, asks each of
mutmut's own code in a scratch project, so a patched or upgraded mutmut that
moved one fails there, naming it, before a sweep relies on it.

### Go: `gremlins`

~~~bash
go install github.com/go-gremlins/gremlins/cmd/gremlins@v0.10.0
which gremlins    # expect: ~/go/bin/gremlins
~~~

`~/go/bin` should already be in `$PATH`; verify with `echo $PATH`.  The runner
refuses a gremlins of any other release than the one
`docs/MUTATION_BENCH.yaml` pins.  It reads the release Go recorded in the
binary (`go version -m`), since `gremlins --version` prints `dev` for a binary
`go install` built.

The lane's gremlins reads no configuration but `go/.gremlins.yaml`.  The lane
names the file by `--config`, so a `.gremlins.yaml` under `/etc/gremlins`, the
XDG config home or `~/.gremlins`, any of which gremlins would otherwise read in
its place, is never read, and it starts gremlins with every `GREMLINS_`
variable removed from its environment, since gremlins reads such a variable
ahead of the file (`tools/mutation_go.py`).

(Per the table above, `gremlins` substitutes for the AGENTS.md-named
`go-mutesting`, with operators of its own for the same intent.)

### Rust: `cargo-mutants`

~~~bash
cargo install cargo-mutants --version 27.1.0 --locked
cargo mutants --version    # expect the version docs/MUTATION_BENCH.yaml records
~~~

The record pins the version exactly and the runner refuses any other, for the
reason mutmut is pinned: two releases generate different mutant sets, and a
baseline is a count of one set.  Bumping the pin re-measures the Rust row.

The sweep mutates scratch copies of the whole tree: `HEAD` with the
uncommitted diff to the tracked files applied (an untracked file is not
carried), each a detached worktree under the system's temporary directory,
with cargo-mutants run `--in-place` inside it.  The copy cargo-mutants makes by
default holds the crate alone, and the crate's suite includes the DBC corpus
and the parity snapshots under `python/` at compile time and reads the
documents under `docs/` at run time, so a copy of the crate alone does not
build.  A copy holds one mutant at a time, and a mutant's cost is mostly the
incremental build of the test binary, which leaves a runner's other cores
idle, so the sweep runs as shards side by side, one per CPU up to four, each
in a copy of its own: cargo-mutants lists the mutants once (`--list --json`),
each copy sweeps its `--shard k/N` of them, and the runner merges the shards'
`outcomes.json` into one, refusing a mutant two shards swept, one no shard
swept, or one the listing does not name.  The sweep's builds carry no debug
information, set for the sweep alone (`CARGO_PROFILE_DEV_DEBUG=0`), since a
mutant's cost is the incremental build of the crate's tests.  On four CPUs the
sweep took 609 s whole, 479 s in four shards and 361 s in four shards without
debug information, to one verdict.  In CI the sweep runs as jobs on runners of
their own (`ALETHEIA_MUTATION_RUST_STAGE`, their number `RUST_JOBS` in
`tools/mutation_rust.py`), each four of the jobs' shards whatever CPUs it was
given, so the shards of all the jobs partition one listing; each job keeps that
listing beside its shards, and the `mutation merge` job holds the listings to
each other and to this commit, then merges every shard as one sweep's.  The tree itself never holds a
mutant, so a test run or a commit may go on beside a sweep; the suite loads the
tree's own `build/libaletheia-ffi.so`, so the kernel is not rebuilt while a
sweep runs.  A sweep killed outright leaves its copies behind, where `git
worktree list` shows them and `git worktree remove --force <path>` clears
each.  What is mutated
and with which features is `rust/.cargo/mutants.toml`, read from the crate, so
every sweep makes one set.

### C++: `Mull`

The project supports only the latest stable Clang (23), and UB can differ
between compiler versions, so the mutation lane MUST test clang-23 codegen.
No prebuilt Mull deb ships past LLVM 15, and Mull 0.34.1 itself stops at LLVM
22, so `tools/build_mull.sh` **builds Mull from source** against the system
LLVM-23 with the patch that lets it see LLVM 23: its supported-version list,
the one call in libirm that LLVM 23 removed, and libirm taken at the commit
that truncates a call replacement's constant to the call's width, without which
`cxx_replace_scalar_call` aborts clang on the first `bool`-returning call it
meets. The same build gives every mutant an identifier of its own
(`tools/mull/mull-unique-mutant-ids.patch`): Mull names a mutant by mutator and
source range, so two mutations of one statement (a temporary's destructor on
the normal path and in the exception-cleanup landing pad) or two instantiations
of one template shared a name, and the trampoline ran only the last clone it
registered while the report counted the others under it. The identifier gains a
seventh part, a hash of the function's mangled name and an ordinal among that
function's mutants of the same range, so every clone runs and is reported on
its own; `tools/check_mull_plugin_facts.py` holds the installed plugin to that
patch when the Mull pin or its patches move, and the census of every sweep is
held to the identifiers' shape by `tools/mutation_cpp_census.py`. The same
build teaches the two
call mutators the `invoke` instruction
(`tools/mull/libirm-void-call-mutator.patch`,
`tools/mull/libirm-scalar-call-invoke.patch`): at `-O0` with exceptions on, a
call that can throw is an `invoke`, a different opcode, so as shipped neither
mutator ever reached a call the source writes that can throw, and the void-call
mutator reached only the implicit destructors of temporaries, which are
`noexcept`. The same build lets both call mutators reach a call through a
function pointer, which libirm refused as indirect
(`tools/mull/libirm-call-replacement-indirect.patch`,
`tools/mull/libirm-void-call-indirect.patch`): the backend calls every kernel
entry through one, so before it no mutant dropped a kernel call or made the
kernel answer something else. And it adds two replacements the scalar one
could not make (`tools/mull/mull-call-replacement-kinds.patch`): the scalar
constant truncates to false on a call returning `bool`, so
`cxx_replace_bool_call_true` is the other answer, and
`cxx_replace_pointer_call_null` answers a pointer-returning call with null,
made only where null is an answer the caller reads, a call through a function
pointer or a result compared with null, since a string's data or an
exception's message never answers null and replacing it would measure the
language's undefined behaviour. The lane refuses a census of the whole tree
that carries no such mutant, or one on a line reading an exception's message
through `what()` (`tools/mutation_cpp_pointer_calls.py`). The implicit
destructors of temporaries are a mutator of their own,
`cxx_remove_implicit_destructor` (`tools/mull/mull-implicit-destructor-mutator.patch`),
which `cpp/mull.yml` leaves out of the swept set: it removes a call the
compiler emits and the source never writes, and on this tree every one it
reaches is the destructor of a temporary a value-returning function handed to
a container, moved from before it runs, so no defect in the project can change
what the removal does. It stays in the plugin so that such a removal is never
reported as the removal of a call the source wrote. A released handle or
string is held to its release by a test reading the recording kernel's close
and free counts, so a removed release reads as a count that did not move. The
binaries land in
`~/.local/bin/` (no sudo for the copy), which the project assumes is on
`$PATH` (see CLAUDE.md § Development Environment).

Two instruments make a mutant observable that no assertion on a result could
see. The allocation-fault harness also counts a
call's allocations, so a container reserved ahead is told from one left to
grow, and the ack fast path from the parse it skips; its sweeps find a call's
own allocations by one recorded run, naming the frames above each, so the
allocations of a vendored library, which may not be failed, are never failed,
and the loaders are swept whole. And a kernel stand-in the build makes beside
the library (`haskell-shim/test/recording_kernel.c`) carries every symbol the
backend and the renderer resolve, refuses the kernel's entries with a message quoting their arguments,
which is the one way to read what the backend marshals to an entry whose
arguments the real kernel acknowledges without reading: the timestamp of an
error or remote event, and the CAN-FD bus bits of a frame; and it counts the
closes and frees it is handed, which is how a test reads that a handle or a
string was released.

A destructor a container's growth would run while it throws is reached by
failing an allocation, which `cpp/tests/alloc_fault.cpp` does: it replaces the
program's allocation functions, counts the blocks the program holds, and fails
one chosen allocation of a call, so a cleanup path that drops what it owns
shows as a count that did not come back. The sweeps over the decoders and the
builders are in `cpp/tests/unit_tests_alloc_fault.cpp`. They build in the
lanes that run without a sanitizer, because a sanitizer runtime carries the
same allocation functions and the two cannot be linked together, and they
leave the JSON library's own allocations alone, since that library flattens a
document onto a heap-allocated stack from a destructor and an exception
leaving a destructor ends the program. `tools/check_json_cleanup_abort.py`
holds both halves of that, with a program of its own
(`cpp/tests/json_cleanup_abort.cpp`), whenever the library's release moves.

~~~bash
# System LLVM-23 + clang-23 (one-time; apt.llvm.org on Ubuntu, the archive on Debian).
sudo apt install clang-23 llvm-23-dev libclang-23-dev

# Build Mull 0.34.1 from source into ~/.local/bin.  bazelisk is fetched there
# and reads Mull's .bazelversion; the build uses the system LLVM via
# /usr/lib/llvm-23, so no LLVM is downloaded.
tools/build_mull.sh

# Verify: a from-source build prints the unstamped banner.
mull-runner-23 --version    # mull-runner {STABLE_MULL_VERSION}
~~~

`mull-runner` / `mull-reporter` are Rust binaries; `mull-ir-frontend-23` is a
C++ clang plugin `.so`.  The standard build (`cmake -B build`) also requires
`clang++-23` (the project supports the latest stable Clang only; g++
unsupported); the mutation lane uses the same `clang++-23` inside its
dedicated tree, `cpp/build-mutation/`, a sliced leg's under
`cpp/build-mutation-<n>/`.  In CI one job of each run restores the from-source
Mull build (keyed on its build script, its patches and the LLVM version) or
makes it, and hands it to every C++ lane, so no lane builds it beside a sweep.
CI also caches the clang-23 debs and, per leg, the compiler cache
of its tree's objects under a cap the leg's own comment sizes from a
measurement, `tools/mutation_ccache_evict.sh` evicting before the save every
entry a build did not use unless a compile failed or nothing compiled; see
`.github/workflows/pr-heavy-lanes.yml`.  The repository's Actions cache as a
whole is kept under its ceiling by `.github/workflows/cache-prune.yml`, which
runs `tools/prune_actions_cache.py` on every closed pull request and once a
day: a closed request's entries, which nothing can restore, and the entries on
`main` past the newest few under each commit-suffixed key prefix are deleted,
and nothing else is.

On a pull request the runner sweeps only the bindings whose directory the diff
against `main` touches, and each CI lane installs only the toolchain its own
sweep needs: the lane asks `tools/mutation_scope.py`, which reads that same
scope, ahead of its install steps rather than after them. A change under the
Agda kernel, the FFI shim, any module of this harness, the Mull build and its
patches, the recorded baselines, the workflow the lanes run in or the one that
prepares their kernel, a gate on a pinned tool's fact that a lane
runs, or how such gates read the branch is every binding's change, and a push
to `main`, whose diff is empty, sweeps every binding.
Set `ALETHEIA_MUTATION_NO_DIFF_SCOPE=1` to sweep everything regardless.

## Running the lane

### Via the orchestrator (recommended)

~~~bash
python/.venv/bin/python -m tools.run_ci --mutation                 # always-on steps + mutation lane
python/.venv/bin/python -m tools.run_ci --full                     # everything (san + repro + stability + mutation)
ALETHEIA_MUTATION_CHECK=1 python/.venv/bin/python -m tools.run_ci  # legacy env-var trigger (still supported)
~~~

Exit code 0 = lane clean; exit code 1 = drift gate failed (see
`benchmarks/mutation/<short-sha>/summary.json` for the diagnostic).

The local run sweeps the C++ tree whole. Where the branch moves what the C++
slicing rests on, or has nothing committed yet, it also builds and dry-runs
each slice and holds their union to the whole tree's census, the comparison
the `mutation merge` job makes of the legs' reports. Since that comparison
reads dry runs where the merge reads sweeps, a sweep's own report is also held
to a dry run of the build it swept: the whole tree's in a local run, and the
first slice's in CI's first C++ leg.  CI records the whole tree's census in a
lane of its own, `cpp-census`, which sweeps nothing and installs nothing where
no pin of that gate moved.

### Per-binding directly

~~~bash
# Python
cd python && ALETHEIA_LIB=$PWD/../build/libaletheia-ffi.so .venv/bin/mutmut run
.venv/bin/mutmut results

# Go (needs build/libaletheia-ffi.so).  The lane's own tool, which sweeps a
# scratch copy of the tree, names the built kernel to the tests as ALETHEIA_LIB,
# and skips the doc-example harness and the Examples.
ALETHEIA_MUTATION_SKIP_PYTHON=1 ALETHEIA_MUTATION_SKIP_CPP=1 ALETHEIA_MUTATION_SKIP_RUST=1 \
  python/.venv/bin/python -m tools.mutation_run

# Rust (needs build/libaletheia-ffi.so, which the suite loads through
# ALETHEIA_LIB).  The lane's own tool, which sweeps a scratch copy of the tree.
ALETHEIA_MUTATION_SKIP_PYTHON=1 ALETHEIA_MUTATION_SKIP_GO=1 ALETHEIA_MUTATION_SKIP_CPP=1 \
  python/.venv/bin/python -m tools.mutation_run

# C++ (needs build/libaletheia-ffi.so: the ALETHEIA_MUTATION build folds the
# real-.so integration tests into unit_tests to cover FfiBackend, so run
# `cabal run shake -- build` first).
# The suites that need a process of their own for the renderer and the
# runtime run as the binary's children (cpp/tests/fresh_process_tests.cpp),
# each under the mutant it inherits.
# The tree is built without a sanitizer, under libstdc++'s debug mode, and
# carries the allocation-fault sweeps, which a sanitizer could not share a
# binary with because it defines the allocation functions they replace.
# The lane's own tool, which builds the tree through the lane's own build and
# sweeps it in the lane's environment with the lane's argv.
ALETHEIA_MUTATION_SKIP_PYTHON=1 ALETHEIA_MUTATION_SKIP_GO=1 ALETHEIA_MUTATION_SKIP_RUST=1 \
  python/.venv/bin/python -m tools.mutation_run
~~~

Per-binding skip env vars (useful for partial runs):

~~~bash
ALETHEIA_MUTATION_SKIP_PYTHON=1   # skip Python lane only
ALETHEIA_MUTATION_SKIP_GO=1       # skip Go lane only
ALETHEIA_MUTATION_SKIP_CPP=1      # skip C++ lane only
ALETHEIA_MUTATION_SKIP_RUST=1     # skip Rust lane only
~~~

The C++ lane in legs, as CI runs it: each slice in a job of its own, then the
merge (unset, the runner sweeps the tree whole in one process):

~~~bash
ALETHEIA_MUTATION_CPP_STAGE=1       # sweep slice 1; reports as cpp-1, judges nothing
                                    # likewise each other slice
ALETHEIA_MUTATION_CPP_STAGE=merge \
ALETHEIA_MUTATION_CPP_LEGS=<dir>    # sweep nothing; merge every slice's reports found under <dir>
~~~

The Python lane in shards likewise, each shard's artifact directory moved
under one directory before the merge (unset, every mutant is tested in one
process):

~~~bash
ALETHEIA_MUTATION_PYTHON_STAGE=1        # test the first shard's deal; reports as python-1
                                        # likewise shard 2
ALETHEIA_MUTATION_PYTHON_STAGE=merge \
ALETHEIA_MUTATION_PYTHON_SHARDS=<dir>   # test nothing; merge every shard's reports under <dir>
~~~

## Setting / updating a baseline

After a clean run on `main`:

~~~bash
ALETHEIA_MUTATION_CHECK=1 python/.venv/bin/python -m tools.run_ci
cat benchmarks/mutation/<short-sha>/summary.json
# Edit docs/MUTATION_BENCH.yaml: replace `survivors: null` with the observed count
# Commit the YAML edit with rationale ("baseline established at <sha>; <N> survivors")
~~~

A baseline regression (observed > baseline) MUST be addressed by:

1. Investigating the new survivor in `benchmarks/mutation/<short-sha>/<binding>.raw.txt`
2. Either: writing a test that kills the mutant (preferred), OR adding a
   `# pragma: mutmut-no-mutate` comment block at the source site naming
   why the mutant is equivalent / unreachable / non-operational (per
   AGENTS.md "an unjustified survivor is a test gap"). For C++, a survivor
   that is kept is also recorded in the baseline's `survivors_ledger` in
   `docs/MUTATION_BENCH.yaml`, by mutator, repository-relative file, the text
   of its source line and how many share that line; the lane refuses a
   survivor the ledger does not name even at an unchanged count, and refuses
   a row that no longer survives as a stale record. The Rust lane keys its rows the
   same way, the mutator being the mutation cargo-mutants names less its
   position, read from `mutants.out/outcomes.json` under the lane's `rust/`
   artifact directory. The lane's `cpp-mull.json` artifact
   is Mull's Elements report, in CI the union of the legs' reports, and
   `tools.mutation_cpp.elements_survivor_rows` renders its survivors in the
   ledger's row shape. Beside each leg's Elements report the lane keeps
   Mull's SQLite report of it, which is where the kill routes are read from. To run one C++ mutant alone
   against a test, set its identifier from the Elements report as an
   environment variable of the mutation binary:
   `env "<id>=1" cpp/build-mutation/unit_tests '<filter>'`.
3. Re-running the lane to confirm no regression.

A baseline IMPROVEMENT (observed < baseline) fails the lane as a stale record
until the change that made it lowers the record by the same YAML edit.

## Forward-revert verification protocol

Every gate's shape is verified by injecting a violation and confirming the gate
fires with a precise diagnostic.

### Static gate (`tools/check_mutation_setup.py`)

~~~bash
# Inject violation: rename a hot-path entry in YAML to a non-existent path.
sed -i 's|aletheia/client/_client.py|aletheia/client/_NONEXISTENT.py|' \
    docs/MUTATION_BENCH.yaml
python/.venv/bin/python -m tools.check_mutation_setup
# Expect: exit 1 with diagnostic naming the missing path.

# Restore.
git checkout docs/MUTATION_BENCH.yaml
python/.venv/bin/python -m tools.check_mutation_setup
# Expect: exit 0, its OK line counting the hot-path sources present.
~~~

### Drift gate (per binding)

~~~bash
# Set baseline to 0 in YAML for one binding.
# Inject a survivor by replacing an assertion with a tautology
# (e.g. `assert x == 1` -> `assert x == x`).
# Run the mutation lane.
ALETHEIA_MUTATION_CHECK=1 python/.venv/bin/python -m tools.run_ci
# Expect: exit 1 with summary.json showing observed_survivors > baseline.

# Restore source + YAML; re-run.
git checkout python/aletheia/client/_client.py docs/MUTATION_BENCH.yaml
ALETHEIA_MUTATION_CHECK=1 python/.venv/bin/python -m tools.run_ci
# Expect: exit 0.
~~~

## CI wiring

| Step | Frequency | Cost | Trigger |
|---|---|---|---|
| Static gate (`check-mutation-setup`) | Every push (via pre-push hook) | <1 sec | Always-on (`check-mutation-setup`) in `run_ci.py` |
| Dynamic gate (`mutation testing`) | Per PR | ~30 min - 2 hrs | Opt-in via `--mutation` / `ALETHEIA_MUTATION_CHECK=1` |

The static gate holds the invariants its module docstring lists, a hot-path
file renamed or removed without a YAML update among them.  The dynamic gate is
the actual mutation pass; per AGENTS/python.md, "once per PR is sufficient".

## The C++ lane's slices, and the weights they are cut on

The C++ sweep is the slowest of the four, and one CI job charged the clock
of the whole tree's sweep against a single runner.  The tree is therefore
swept by one job per slice, each building it under a Mull configuration that holds
the other slices' files out, so a job carries its own slice's mutants alone.
The `mutation merge` job unions the slices, and that union is the verdict the
drift gate reads.

**Nothing keeps a list of which file is in which slice.**  The set a slice can
claim is derived: every tracked file under `cpp/src`, `cpp/include` and
`cpp/benchmarks` that `cpp/mull.yml` does not already hold out, the last for
the harnesses' code the unit tests build: the benchmark's timed loops and its
report's destination, rules and write check, and the stability harness's reads
and report.  A file added to the library is in that set the moment it is
tracked, and `tools/mutation_cpp_slices.py` computes the partition from it.
The slices state what they *hold out* rather than what they claim, which
decides how a mistake surfaces: a file no slice claims is
mutated by every slice, so its mutants arrive once per slice and the merge
refuses the repeated identifiers.  Stating what a slice claims would instead
drop that file and report the smaller census as a clean sweep.

Three refusals guard the union.  A mutant carried by two slices is refused by
identity, as above.  A union off the recorded `total_mutants` is
refused either way: short of it is what a slice that carried fewer files than
the partition gave it reads as, and past it, or short by a deliberate
removal, is a surface the record does not follow, which the change that
moved it records in the same commit, the way the survivors baseline is.  And
the union is held to the pointer-call rule, as a census swept in one process is.

**The weights are balance, never coverage, and they are reviewed on a
schedule.**  The partition is balanced by the figures under `runs_by_file`
in `docs/MUTATION_BENCH.yaml`: the suite runs each file's mutants cost when
the weights were last taken, a suite run being a mutant's run time divided by
its leg's unmutated run.  The unit holds a file's figure across the CI runners
a leg draws, which differ in speed.  Over three pairs of CI runs, each pair
sweeping one state of the C++ sources, each file of 2 percent of the tree or
more in either run of a pair gets 0.82 to 1.22 times the other run's figure,
and the slices cut on one run of a pair cost 2.1 to 12.9 percent over an equal
share on the other.  The weights are runs rather than mutant counts because a
mutant's cost varies by file: cut on mutant counts, run 37091833867's slices
cost 92, 134 and 290 suite runs; cut on its runs, 172, 172 and 172.  A file
the record does not name
still lands in a slice; it simply weighs nothing, which is right for the files
that carry no mutants and costs a newly added file some balance until the
weights are re-taken.  Because adding code adds mutants and nothing refuses
that, the figures age quietly in one direction.  So the merge prints beside
its verdict what the heaviest slice costs under the recorded cut, run over
the sweep just measured, against what it costs under a cut on that sweep's
own figures.  An equal share is not the comparison: one file can outweigh a
share, and no cut goes below the heaviest file, so a record that still cuts
as well as the figures allow reads as no drift.  Computed over the run the
weights were taken from, it reads 0.0 percent over; the figure grows as the
surface outgrows the record, and the review that re-takes the weights is
scheduled against it rather than against a date (AGENTS.md § Universal Rules;
the task list carries it).  The figures are read from a CI merge and compared
with one, since the unit does not hold across hosts: a local whole-tree sweep
on another host, its mutants twenty at a time against a CI leg's four, read
0.30 to 0.94 of the CI figures for the files of 2 percent or more.  Each leg
writes its
figures beside its reports, because only its own log prints its unmutated
run, and the merge sums the legs into `cpp-runs.json`; re-take by copying
that file's mapping into `runs_by_file` from a CI run's `mutation merge`
artifact.

Changing the partition changes every slice's configuration, which the compiler
cache keys on, so the run after such a change rebuilds every slice's tree.  It is
also why a slice's build tree records the digest of the configuration it was
built under and is discarded when that differs: nothing in CMake knows an
object depends on the Mull configuration, so a tree left from another slice
would answer a rebuild by doing nothing and sweep the other slice's mutants.

## Scope notes

**Cluster 7 ships infrastructure, not survivor elimination.**  The
threshold model treats baseline as a starting point: the first run sets
it via an explicit YAML edit; subsequent runs are held to it both ways.
Eliminating the initial baseline survivors is a separate follow-up
backlog item: they are individual findings (per AGENTS.md "an unjustified
survivor is a test gap"), each tracked / addressed in their own PRs.

The infrastructure was designed so that the survivor-elimination work is
incremental: kill one mutant by adding a test → re-run lane → update YAML
baseline `survivors` count downward → commit.  No tooling re-bootstrap
needed.

## See also

- `AGENTS.md` cat 14(g) (Python / Go / C++ / Rust): what each lane is pointed at and what a survivor owes
- `docs/MUTATION_BENCH.yaml`: each binding's tool, hot-path files and baseline
- the mutation tools, each with its job: [§ Architecture](#architecture)
- `docs/operations/STABILITY.md`: sibling opt-in lane
- `docs/development/CI_LOCAL.md`: three-layer CI architecture
