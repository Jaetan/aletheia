# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""tools/run_ci.py — Offline CI orchestrator.

Chains the full gate sweep a commit message's "all gates clean" claim is
asserted against, plus the offline enforcers (check-changelog,
check-gate-claim).  Captures all output to a timestamped log in the records
directory, outside the checkout, that
``python/.venv/bin/python -m tools._records`` prints (``tools/_records.py``),
made when absent.  The log's header records a digest of the build sources the
sweep observed, and the sweep exports that digest to every step it runs, so
the gate-claim enforcer reads whether a sweep observed a commit's content from
this provenance rather than from a timestamp.  A ``--fast`` sweep runs a
subset and records no digest.  The header also records the tree of the tracked
content the sweep observed, measured again in the summary: the record a push
asks for (``tools/sweep_evidence.py``).  A subset sweep, a CI sweep beside an
untracked file and one whose tree moved while it ran record no tree.  Outside
CI a run beside a file git neither tracks nor ignores is refused before its
first step, each such file named: the gates that read git's list of files
would pass over it.

Invoked from:
  * ``python -m tools.run_ci`` (direct, manual or scripted), before a push
  * ``.git/hooks/pre-push`` (installed by tools/install_hooks.py), when no
    passing sweep of the pushed tree is on record

Deliberately NOT exposed as a Shake ``phony "ci"`` target — the runner's
inner ``cabal run shake -- build`` invocation fails to acquire
cabal-install's ``dist-newstyle/`` flock when the parent process is itself
``cabal run``.  Direct invocation avoids the flock-recursion entirely.  See
Shakefile.hs comment block where the ``ci`` phony would otherwise live.

═══ ALWAYS-ON STEPS ═══

Steps register into per-toolchain lanes; ``build`` runs first and alone (it
writes the ``.so`` and the generated code the lanes read), then the lanes run
serially (default) or concurrently (``--parallel`` — see
``tools/_scheduler.py``).  Every step runs unless a step it needs did not
pass: a step names, as its ``needs``, the build or the earlier steps of its
lane whose output it reads, and the summary counts and names each step not
run with the step it needed.  ``--lanes`` runs the named
lanes alone, ``build`` still first: full CI runs the sweep in parts, each on a
runner of its own (``.github/workflows/pr-full-ci.yml``), and a sweep of some
lanes records no build-source digest.  The always-on steps, by lane:

  Agda gates:
    - build           — produces libaletheia-ffi.so with a plain
      `cabal run shake -- build` (warm-cache no-op; separate prereq; a build
      failure stops only the steps that need it).
    - build staleness — the staleness gate (tools/check_build_incremental.py —
      ~2 .so relinks), only when a build-graph file changed
      (--build-staleness=auto, the default) or always on push:main
      (--build-staleness=always); it relinks the .so, so it runs alone after
      every lane.
    - agda gates      — every remaining cabal-shake gate folded into ONE
      `cabal run shake -- <targets>` call (AGDA_SHAKE_TARGETS).  Shake runs the
      independent phony rules concurrently (shakeThreads=0) — the two heavy proof
      checks overlap at ~2.3 GiB peak when a few proof modules re-check, and a
      whole-side re-check stays under the warm checker's heap cap
      (`AGDA_HEAP_CAP`, tools/_warm.py) — and pays the per-process cabal/shake
      startup + build-graph re-validation once instead of once per gate.  The
      targets are `AGDA_SHAKE_TARGETS` in tools/_ci_steps.py, and
      `tools/check_gates_reached.py` holds every Shake check target to that list
      or to a rule that needs it.  Shake runs every target whatever another
      answered (`--keep-going`) and names each that failed on stderr
      (surfaced in the failure tail).
  Branch-scoped IWYU gates (separate — they read the .agdai the gates write):
    - iwyu — `tools/iwyu.py --check --diff` (or `--all` under --iwyu-all, the
      merge-gate scope) on .agda files.  The single `.agdai`-reader tool judges
      BOTH named imports (`using`/`renaming` → USED/DEAD/UNRESOLVED) and wildcard
      `open import M` (DEAD/REDUNDANT/NARROWABLE) in one warm process; fails on
      any finding.  Empty diff ⇒ no-op.
    - iwyu-self-test — `tools/iwyu.py --self-test` validates the reader against
      the synthetic fixture matrix (it replaced the retired recompile oracle).
  Binding tests:
    - Python pytest (deterministic lane)
    - Python pytest --markdown-docs (Cat 32 doc-example harness)
    - Python pytest -X dev (Cat 34a; surfaces ResourceWarning, debug asyncio,
      deprecation noise)
    - Python pytest --random-order (Cat 14f test-isolation; AGENTS.md "both
      lanes must stay green"), the two in a lane beside the deterministic one
    - Go test -race
    - C++ ctest, after the test tree's configure and build, each a step
    - Rust cargo test, after a step building each crate's tests (FFI
      lifecycle; ALETHEIA_LIB → built .so)
  Lints:
    - ruff check, and ruff format --check as a step of its own (Python —
      `select=["ALL"]`)
    - basedpyright (Python — zero errors, zero warnings)
    - pylint (Python — any message fails the run)
      ruff reads python/ whole, the other two its aletheia/ tests/ benchmarks/;
      all three read the root's Python, ROOT_PYTHON in _ci_steps.py.
    - check-precise-hints (Python type hints held to docs/PYTHON_IMPRECISE_HINTS.yaml)
    - check-test-determinism (tests' physical time and threads held to docs/TEST_DETERMINISM.yaml,
      the wider net's other words to tools/_determinism_dismissals.py)
    - gofmt -l + go vet (Go)
    - clang-format --dry-run --Werror (C++)
    - clang-tidy -p build-tidy, after that tree's configure (C++ — mandatory
      per AGENTS.md § Step 4); every other gate reading a compile database
      reads that tree's or one of its own lane's (tools/_cpp_trees.py)
    - Rust cargo fmt --check + clippy -D warnings
  GHA meta-checks:
    - actionlint (workflow YAML lint, skipped if not installed)
    - check-action-pins
    - check-workflow-permissions
  Source-hygiene gate:
    - check-spdx-headers (SPDX license header on every source/build file)
    - check-source-length (no tracked code file over 1000 lines)
    - check-venv-convention (exactly one venv, at python/.venv)
  C++ sanitizer lanes (run last):
    - ubsan ctest (full ctest against -DALETHEIA_SANITIZER=undefined; always-on
      after UB in Rational::from_double shipped undetected as an opt-in lane)
    - asan ctest (the same battery against -DALETHEIA_SANITIZER=address, with
      stack-use-after-return detection asked for by name; the one always-on
      gate that reads the lifetime of a reference)

═══ OPT-IN LANES ═══

Each opt-in lane is gated on EITHER a command-line flag OR an environment
variable.  Precedence: CLI flag overrides env var; env var overrides default
(off).  ``--full`` enables every opt-in lane.  ``--no-<lane>`` disables a
lane that env vars would otherwise enable (useful when the pre-push hook is
running in a context where one lane is too slow).

  ──────────────────────────────────────────────────────────────────────
  Flag           Env var                       Cost  Wires which lane
  ──────────────────────────────────────────────────────────────────────
  --repro        ALETHEIA_REPRO_CHECK=1        ~10m  check-reproducible-build
  --stability    ALETHEIA_STABILITY_CHECK=1    ~5m   stability bench
  --mutation     ALETHEIA_MUTATION_CHECK=1     ~30m+ mutation testing lane
  --coverage     ALETHEIA_COVERAGE_CHECK=1     ~3m   coverage floors, per binding
  ──────────────────────────────────────────────────────────────────────
  --full         (all four above)              ~45m+ all opt-ins

Total wall-time: ~22-27 min always-on (incl. the two sanitizer ctest
lanes, which run concurrently with each other and the cpp lane), plus
enabled opt-ins.  ``--full`` on a warm host typically lands in 45-85 min;
cold (no test cache, no Mull build-mutation tree) closer to 55-115 min.

═══ Python venv pinning ═══

The Python lanes prefer ``python/.venv/bin/python3`` over
the system ``python3`` so dev extras (``pytest-markdown-docs``,
``pytest-random-order``, ``hypothesis``, ``mutmut``) resolve.  Bootstrap
the venv once via:

  python3 -m venv python/.venv
  python/.venv/bin/pip install -e python/.[dev,mutation]

Without it the new lanes hard-fail with a precise ``ModuleNotFoundError``
rather than silently skipping.

═══ Exit codes ═══

  0 — all enabled steps passed (or skipped where allowed).
  1 — at least one step failed; tail of log printed to stderr.
  2 — usage error (e.g., not in a git repo, missing dependency, bad flag, a
      records directory named by a relative path or inside the checkout).

═══ See also ═══

  - docs/development/CI_LOCAL.md       — three-layer CI architecture
  - docs/operations/STABILITY.md       — opt-in stability lane
  - docs/operations/MUTATION.md        — opt-in mutation lane
  - docs/operations/COVERAGE.md        — opt-in coverage lane
"""

from __future__ import annotations

import datetime as dt
import json
import os
import re
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType, TextIO

from tools import _run_ci_options
from tools._ci_progress import progress_of
from tools._ci_steps import FAST_STEPS, HEAVY_STEPS, STEPS_AFTER_THE_LANES, register_all_steps
from tools._common import BUILD_STEP, GateName, emit, find_executable, git_toplevel
from tools._cpp_trees import RUNS_AFTER
from tools._records import UnusableRecordsDirError, environment, records_dir
from tools._resources import cpu_budget, is_ci
from tools._run_ci_options import LaneName, OptInOptions
from tools._scheduler import (
    Step,
    StepEvent,
    StepNotRun,
    StepResult,
    Watch,
    run_lanes,
    step_file,
    unmet_needs,
)
from tools.check_gate_claim import (
    SOURCES_ENV,
    SOURCES_LINE,
    SOURCES_UNRECORDED,
    LogLine,
    sources_digest_of_worktree,
)
from tools.sweep_evidence import (
    TREE_LINE,
    TREE_MOVED,
    TREE_UNRECORDED_SUBSET,
    TREE_UNRECORDED_UNTRACKED,
    TreeId,
    untracked_files,
    worktree_tree,
)

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Sequence

    from tools._common import ExecutorFactory
    from tools._scheduler import StepOutcome

# Why a requested subset of lanes is refused, as the sweep prints it.
LaneRefusal = NewType("LaneRefusal", str)

# Number of trailing log lines echoed to stderr when a step fails.
FAILURE_TAIL_LINES = 50

# Toolchain lane inferred from a step's cwd directory name.  Binding/lint steps
# run under python/ go/ cpp/ rust/, so their cwd unambiguously names their lane
# (steps sharing a toolchain dir — pytest+lints, ctest and the CLI parity suite,
# cargo test+clippy — must run serially within one lane).  Shake steps (cwd=None,
# shared build-dir lock) are tagged explicitly "agda"; light meta/opt-in steps
# fall to "misc".  "misc" never holds a `cabal run shake` step, so two Shake
# invocations can never land in different lanes and deadlock on the build lock.
_LANE_BY_DIR: dict[str, str] = {"python": "python", "go": "go", "cpp": "cpp", "rust": "rust"}

_INVALID_BRANCH_CHAR = re.compile(r"[^A-Za-z0-9_.-]")


def _open_log(path: Path) -> TextIO:
    """Open ``path`` for UTF-8 writing as the run's long-lived log handle.

    The handle outlives any single step — it is teed to throughout the sweep
    and closed explicitly in ``Runner.finalize`` — so a ``with`` block does not
    fit; ownership lives with the ``Runner`` instance.
    """
    return path.open("w", encoding="utf-8")


def _git_root() -> Path:
    """Return the enclosing git work-tree root, exiting 2 if outside one."""
    try:
        return git_toplevel(Path.cwd())
    except RuntimeError:
        _ = sys.stderr.write("run-ci: not inside a git repo\n")
        sys.exit(2)


def _git_value(repo_root: Path, *args: str) -> str:
    """Return the stripped stdout of ``git <args>`` run in ``repo_root``."""
    result = subprocess.run(
        [find_executable("git"), *args],
        capture_output=True,
        text=True,
        cwd=repo_root,
        check=True,
    )
    return result.stdout.strip()


def _why(result: StepResult) -> Prose:
    """Say how a failed step ended: stopped or failed by the watchdog, or with its exit status."""
    if result.stalled:
        return Prose(f"stopped by the watchdog, no progress report, exit {result.returncode}")
    if result.unreported:
        return Prose("failed by the watchdog, no progress report, exit 0")
    return Prose(f"exit {result.returncode}")


def _now_utc() -> dt.datetime:
    """Return the current timezone-aware UTC moment."""
    return dt.datetime.now(dt.UTC)


class Partition(NamedTuple):
    """The registered steps as a sweep runs them: the build, the lanes, the steps after them."""

    build: Step | None
    lanes: list[list[Step]]
    after: list[Step]


@dataclass(frozen=True)
class RunContext:
    """Immutable per-run metadata: git identity, log artifact, python interpreter."""

    repo_root: Path
    branch: str
    commit: str
    log_path: Path
    python: str
    # The digest of the build sources the sweep observes, taken before any step
    # runs: the record the gate-claim enforcer reads, and what the summary
    # re-measures to tell whether those sources moved under the sweep.
    sources: str
    # The tree of the tracked content the sweep observes, taken before any step
    # runs, or None beside an untracked file: the record a push asks for
    # (tools/sweep_evidence.py), measured again in the summary.
    tree: TreeId | None = None

    @classmethod
    def discover(cls, repo_root: Path) -> RunContext:
        """Gather git identity, the log path, the interpreter and the source digest.

        The log goes in the records directory, made when absent.  Raises
        ``UnusableRecordsDirError`` when ``ALETHEIA_CI_OUTPUT`` names a relative
        path or a place inside the checkout, before anything is made or asked of git.
        """
        log_dir = records_dir(repo_root, environment())
        log_dir.mkdir(parents=True, exist_ok=True)

        branch = _git_value(repo_root, "rev-parse", "--abbrev-ref", "HEAD")
        commit = _git_value(repo_root, "rev-parse", "HEAD")
        branch_safe = _INVALID_BRANCH_CHAR.sub("_", branch)
        timestamp = _now_utc().strftime("%Y-%m-%dT%H-%M-%SZ")

        # Prefer the project's venv if present so dev-extras (markdown-docs,
        # random-order, hypothesis, mutmut) resolve.  Falls back to python3.14
        # (the project requires Python 3.14 -- PEP 758 syntax in tools/ and
        # requires-python>=3.14 -- so bare python3, often 3.12/3.13, would
        # SyntaxError on the 3.14-only tools).
        venv_python = repo_root / "python" / ".venv" / "bin" / "python3"
        python = str(venv_python) if venv_python.exists() else "python3.14"

        return cls(
            repo_root=repo_root,
            branch=branch,
            commit=commit,
            log_path=log_dir / f"ci-{branch_safe}-{timestamp}.log",
            python=python,
            sources=sources_digest_of_worktree(repo_root),
            tree=worktree_tree(repo_root),
        )


@dataclass
class Runner:
    """Collect gate steps into toolchain lanes, then run them serial or lane-parallel."""

    opts: OptInOptions
    ctx: RunContext
    start: float = field(init=False, default=0.0)
    log_fh: TextIO = field(init=False)
    _progress_lock: threading.Lock = field(init=False, default_factory=threading.Lock)
    _registry: list[Step] = field(init=False, default_factory=list)
    _skips: list[tuple[str, str]] = field(init=False, default_factory=list)

    def __post_init__(self) -> None:
        """Open the log file handle and start the clock."""
        self.start = time.time()
        self.log_fh = _open_log(self.ctx.log_path)

    @property
    def steps_dir(self) -> Path:
        """The directory each step writes its output into as it runs, beside the log."""
        return self.ctx.log_path.with_suffix(".steps")

    @property
    def repo_root(self) -> Path:
        """Return the repository root for this run (proxy onto the context)."""
        return self.ctx.repo_root

    @property
    def python(self) -> str:
        """Return the python interpreter for the binding lanes (context proxy)."""
        return self.ctx.python

    @property
    def registered_steps(self) -> tuple[Step, ...]:
        """The steps registered so far, in registration order.

        A read-only view over the internal registry so a test can assert what
        ``register_all_steps`` (in ``tools/_ci_steps.py``) registered, down to a
        step's command, lane and weight, without reaching into ``_registry``.
        The registration path is otherwise only exercised at real push time,
        where a moved helper referencing a name that no longer resolves after
        the run_ci/_ci_steps split would surface too late.
        """
        return tuple(self._registry)

    @property
    def registered_step_names(self) -> tuple[str, ...]:
        """Names of the steps registered so far, in registration order."""
        return tuple(entry.name for entry in self.registered_steps)

    @property
    def recorded_sources(self) -> str:
        """The build-source digest this sweep vouches for, or the note that it does not.

        The fast tier and a sweep of some lanes run a subset of the steps, so
        their passing summary
        must not read as evidence that every gate observed the tree.
        """
        return SOURCES_UNRECORDED if self._is_subset else self.ctx.sources

    @property
    def recorded_tree(self) -> LogLine:
        """The tree this sweep vouches for, or the note that it vouches for none."""
        if self._is_subset:
            return TREE_UNRECORDED_SUBSET
        return LogLine(self.ctx.tree) if self.ctx.tree is not None else TREE_UNRECORDED_UNTRACKED

    def _tree_at_the_end(self) -> LogLine:
        """Name the tree the summary vouches for: the recorded one, unless it moved meanwhile."""
        if self._is_subset or self.ctx.tree is None:
            return self.recorded_tree
        held = worktree_tree(self.ctx.repo_root) == self.ctx.tree
        return self.recorded_tree if held else TREE_MOVED

    @property
    def _is_subset(self) -> bool:
        """Say whether this sweep runs a subset of the gates: the fast tier, or some lanes."""
        return self.opts.fast or bool(self.opts.only_lanes)

    def _header(self, total: int) -> None:
        """Tee the run banner (branch, commit, sources, step count, mode, opt-ins)."""
        opt_in = " ".join(
            f"+{name}" if enabled else f"-{name}"
            for name, enabled in (
                ("repro", self.opts.lanes.repro),
                ("stability", self.opts.lanes.stability),
                ("mutation", self.opts.lanes.mutation),
                ("coverage", self.opts.lanes.coverage),
            )
        )
        mode = (
            f"parallel (heavy-limit {self.opts.heavy_limit}, {cpu_budget()} workers)"
            if self.opts.parallel
            else "serial"
        )
        self._tee(
            "\n".join(
                [
                    "═══ Aletheia offline CI sweep ═══",
                    f"Started:  {_now_utc():%Y-%m-%d %H:%M:%S UTC}",
                    f"Branch:   {self.ctx.branch}",
                    f"Commit:   {self.ctx.commit}",
                    f"{SOURCES_LINE}{self.recorded_sources}",
                    f"{TREE_LINE}{self.recorded_tree}",
                    f"Steps:    {total}",
                    f"Lanes:    {', '.join(self.opts.only_lanes) or 'all'}",
                    f"Mode:     {mode}",
                    f"Opt-ins:  {opt_in}",
                    f"Log:      {self.ctx.log_path}",
                    f"Outputs:  {self.steps_dir}/<step>.log, written as each step runs",
                ]
            ),
        )

    def _tee(self, text: str) -> None:
        emit(text)
        _ = self.log_fh.write(text + "\n")
        self.log_fh.flush()

    def _tee_err(self, text: str) -> None:
        _ = sys.stderr.write(text + "\n")
        sys.stderr.flush()
        _ = self.log_fh.write(text + "\n")
        self.log_fh.flush()

    def step(
        self,
        name: str,
        cmd: Sequence[str] | str,
        *,
        cwd: Path | None = None,
        lane: str = "misc",
        needs: Sequence[GateName] = (),
    ) -> None:
        """Register a step in its toolchain lane (executed later by :meth:`run`).

        ``cmd`` is an argv list (run directly) or a string (via ``/bin/sh -c``
        for lanes that need pipes / globs / redirection).  ``lane`` groups steps
        that share mutable toolchain state — serial within a lane, concurrent
        across lanes but for those ``RUNS_AFTER`` names.  Left default,
        ``lane`` is inferred from the toolchain directory the cwd lies in, the
        first one below the repository root
        (``_LANE_BY_DIR``); pass it explicitly for Shake steps (cwd=None).
        ``needs`` names the steps whose output this one reads, the build or
        earlier steps of its lane: it runs only once each of them passed.
        Its progress, the lines of its output that report it and how long it may
        go without one, is the one ``tools._ci_progress`` declares for its name.
        "heavy" (OOM-gated in parallel mode) is derived from ``HEAVY_STEPS``.
        """
        if lane == "misc" and cwd is not None and cwd.is_relative_to(self.repo_root):
            top = cwd.relative_to(self.repo_root).parts[:1]
            lane = _LANE_BY_DIR.get(top[0], "misc") if top else "misc"
        self._registry.append(
            Step(
                name=name,
                cmd=cmd,
                cwd=cwd,
                heavy=name in HEAVY_STEPS,
                lane=lane,
                needs=tuple(needs),
                progress=progress_of(GateName(name)),
            ),
        )

    def announce_skip(self, name: str, reason: str) -> None:
        """Record a skipped lane for the banner / log."""
        self._skips.append((name, reason))

    @staticmethod
    def _group_lanes(steps: list[Step]) -> list[list[Step]]:
        """Bucket steps by lane, preserving first-seen lane order and step order.

        A lane that runs after another (``RUNS_AFTER``) shares its bucket.
        """
        lanes: dict[str, list[Step]] = {}
        for entry in steps:
            lane = LaneName(entry.lane)
            lanes.setdefault(RUNS_AFTER.get(lane, lane), []).append(entry)
        return list(lanes.values())

    def _progress(self, event: StepEvent) -> None:
        """Write a live line to stderr the moment a step starts, reports, ends, or is not run.

        A step's report is written when it passes a quarter of the count it
        reports beyond the last one written, short of the whole: at most three
        a count, a report at the whole starting the count again.  A step
        the watchdog stopped or failed is named so.  Fires from worker threads
        under ``--parallel``, hence the lock: each line lands whole.  This is
        the LIVE channel; the deterministic lane-then-step record (full
        outputs, ✓/✗ lines) still lands in the log via :meth:`_emit`, so the
        log's blocks come in the same order run-to-run while the terminal shows
        what is happening as it happens.
        """
        result = event.result
        if event.report is not None:
            line = f"  ⋯ {event.name}: {event.report}"
        elif result is None:
            line = f"  ▶ {event.name} …"
        elif isinstance(result, StepNotRun):
            line = f"  ⊘ {event.name} not run (needs {result.needs})"
        elif result.returncode == 0:
            line = f"  ✓ {event.name} ({int(result.duration)}s)"
        else:
            line = f"  ✗ {event.name} FAILED ({_why(result)}, {int(result.duration)}s)"
        with self._progress_lock:
            _ = sys.stderr.write(line + "\n")
            sys.stderr.flush()

    def _emit(self, result: StepOutcome) -> None:
        """Record one step's deterministic block in the LOG (header, body, ✓/✗/⊘).

        Nothing here reaches the terminal on success: the terminal's record is
        the live :meth:`_progress` channel, and teeing the headers too left the
        report as a burst of content-free header lines separated by blanks.
        The log alone keeps the deterministic lane-then-step blocks — dense,
        with no filler blank lines: the header rule is the block separator,
        and an empty output contributes nothing.  A failure's output tail
        still goes to stderr (the live ✗ line carries no detail).  A step not
        run has no block, only its line naming the step it needed.
        """
        if isinstance(result, StepNotRun):
            _ = self.log_fh.write(
                f"  ⊘ {result.name} not run: it needs {result.needs}, which did not pass\n"
            )
            self.log_fh.flush()
            return
        _ = self.log_fh.write(f"─── {result.name} ({int(result.duration)}s) ───\n")
        if result.output:
            _ = self.log_fh.write(result.output)
            if not result.output.endswith("\n"):
                _ = self.log_fh.write("\n")
        if result.returncode == 0:
            _ = self.log_fh.write(f"  ✓ {result.name} ({int(result.duration)}s)\n")
            self.log_fh.flush()
            return
        _ = self.log_fh.write(
            f"  ✗ {result.name} FAILED ({_why(result)}, {int(result.duration)}s)\n",
        )
        self.log_fh.flush()
        whole = step_file(self.steps_dir, GateName(result.name))
        self._tee_err(f"─── tail of failed step output (the whole of it: {whole}) ───")
        for line in result.output.splitlines()[-FAILURE_TAIL_LINES:]:
            _ = sys.stderr.write(line + "\n")
        sys.stderr.flush()

    def restrict_to(self, names: frozenset[str]) -> list[str]:
        """Keep only registered steps whose name is in *names*; drop the rest.

        Used by the FAST tier (``--fast``): a pure subset filter that never
        alters a step's command, so a commit-time gate can't drift from its
        pre-push definition.  Returns the sorted list of *names* that did NOT
        resolve to a registered step (rename drift) and leaves the registry
        UNCHANGED in that case, so the caller can fail loud rather than silently
        run a smaller sweep.
        """
        kept = [s for s in self._registry if s.name in names]
        missing = sorted(names - {s.name for s in kept})
        if not missing:
            self._registry = kept
        return missing

    def restrict_to_lanes(self, lanes: Sequence[LaneName]) -> LaneRefusal | None:
        """Keep only the named lanes' steps and the ``build`` prereq, or say why not.

        A lane no step registers into is refused, as is a request beside the
        fast tier, which is a subset of its own: a misspelt lane would
        otherwise run a smaller sweep that passes.  The registry is left
        unchanged when the request is refused.
        """
        if self.opts.fast:
            return LaneRefusal("--lanes and --fast each choose a subset; give one")
        known = {LaneName(step.lane) for step in self._registry}
        unknown = sorted(set(lanes) - known)
        if unknown:
            return LaneRefusal(
                f"no step registers into {', '.join(unknown)}; the lanes are "
                + ", ".join(sorted(known))
            )
        _ = self.restrict_to(
            frozenset(s.name for s in self._registry if s.lane in lanes or s.name == "build")
        )
        return None

    def run(self, executor: ExecutorFactory = ThreadPoolExecutor) -> int:
        """Execute build first, then the lanes (serial or parallel); return exit code.

        ``executor`` builds what the parallel lanes run on: a thread pool, and in
        a test an executor that runs each lane on the test's own thread.

        For the duration of a sweep of every gate the digest of the observed
        build sources is exported to every step, which is how the gate-claim
        enforcer, running inside this sweep before any log of it is finished,
        learns which tree the sweep observes.  The variable is restored on
        exit so a caller's environment is left as it was found.
        """
        previous = os.environ.get(SOURCES_ENV)
        if self._is_subset:
            _ = os.environ.pop(SOURCES_ENV, None)
        else:
            os.environ[SOURCES_ENV] = self.ctx.sources
        try:
            return self._run_steps(executor)
        finally:
            if previous is None:
                _ = os.environ.pop(SOURCES_ENV, None)
            else:
                os.environ[SOURCES_ENV] = previous

    def _partition(self) -> Partition:
        """Split the registry into the build, the lanes, and the steps after the lanes.

        `build` writes the .so and the generated code the lanes read, so it
        runs first and alone; when it fails, only the steps needing it stop.
        The steps of ``STEPS_AFTER_THE_LANES`` replace or delete the .so, so
        each runs alone after the lanes.
        """
        named = {GateName(s.name): s for s in self._registry}
        after = [named[name] for name in STEPS_AFTER_THE_LANES if name in named]
        alone = (BUILD_STEP, *STEPS_AFTER_THE_LANES)
        lanes = self._group_lanes([s for s in self._registry if s.name not in alone])
        return Partition(named.get(BUILD_STEP), lanes, after)

    def _refuses_unmet_needs(
        self, build: Step | None, lanes: list[list[Step]], after: list[Step]
    ) -> bool:
        """Name each need neither the build nor an earlier step of its lane answers, if any."""
        checked = [*lanes, *([step] for step in after)]
        unmet = unmet_needs(checked, {GateName(build.name)} if build is not None else ())
        for step, need in unmet:
            self._tee_err(
                f"run-ci: {step} needs {need}, which is neither the build nor an earlier "
                + "step of its lane"
            )
        return bool(unmet)

    def _run_steps(self, executor: ExecutorFactory) -> int:
        """Run the registered steps and finalize; the body of :meth:`run`.

        A need the sweep cannot answer, one that is neither the build nor an
        earlier step of its lane, refuses the sweep before any step runs.
        """
        build, lanes, after = self._partition()
        if self._refuses_unmet_needs(build, lanes, after):
            self.log_fh.close()
            return 2
        total = len(self._registry)
        self._header(total)
        for name, reason in self._skips:
            self._tee_err(f"  ⊘ {name} skipped ({reason})")

        self.steps_dir.mkdir()
        results = self._run_partition(executor, build, lanes, after)
        self._record_progress(results)
        return self._finalize(results, total)

    def _run_partition(
        self,
        executor: ExecutorFactory,
        build: Step | None,
        lanes: list[list[Step]],
        after: list[Step],
    ) -> list[StepOutcome]:
        """Run the build, the lanes, then each step after them, each step writing its file."""
        results: list[StepOutcome] = []
        if build is not None:
            built = run_lanes(
                [[build]],
                heavy_limit=1,
                watch=Watch(self.steps_dir, self._progress),
                executor=None,
            )
            self._emit(built[0])
            results.extend(built)

        lane_results = run_lanes(
            lanes,
            heavy_limit=self.opts.heavy_limit,
            watch=Watch(self.steps_dir, self._progress),
            executor=executor if self.opts.parallel else None,
            before=results,
        )
        for result in lane_results:
            self._emit(result)
        for step in after:
            (outcome,) = run_lanes(
                [[step]],
                heavy_limit=1,
                watch=Watch(self.steps_dir, self._progress),
                executor=None,
                before=results,
            )
            self._emit(outcome)
            lane_results.append(outcome)
        results.extend(lane_results)
        return results

    def _record_progress(self, results: list[StepOutcome]) -> None:
        """Write each step's run time, reports and longest quiet stretch beside the step files.

        ``progress.json`` holds, per step that ran, what the watchdog measured of
        it: what each step's allowance is set from.
        """
        measured = {
            result.name: {
                "seconds": round(result.duration, 1),
                "reports": result.reports,
                "longest_quiet": round(result.longest_quiet, 1),
                "stalled": result.stalled,
            }
            for result in results
            if isinstance(result, StepResult)
        }
        _ = (self.steps_dir / "progress.json").write_text(
            json.dumps(measured, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )

    def _finalize(self, results: list[StepOutcome], total: int) -> int:
        """Tee the summary, close the log, return 0 iff every step passed.

        A passing sweep re-measures the build sources before it vouches for
        them: an edit to one while the steps ran leaves a tree no step is
        known to have observed, so the record it would write is refused and
        the sweep fails, naming the digest it found.  A failed sweep counts
        every step as passed, failed or not run, and names the last two, each
        step not run with the step it needed.
        """
        elapsed = int(time.time() - self.start)
        ran = [r for r in results if isinstance(r, StepResult)]
        failures = [r.name for r in ran if r.returncode != 0]
        not_run = [r for r in results if isinstance(r, StepNotRun)]
        vouching = not failures and not not_run and not self._is_subset
        if vouching and sources_digest_of_worktree(self.ctx.repo_root) != self.ctx.sources:
            self._tee_err("")
            self._tee_err(
                "═══ CI FAILED: every step passed, but the build sources moved during "
                + "the sweep, so no step is known to have observed the tree as it is now ═══",
            )
            self._tee_err(f"Full log: {self.ctx.log_path}")
            self.log_fh.close()
            return 1
        if not failures and not not_run:
            self._tee(
                "\n".join(
                    [
                        "═══ CI summary ═══",
                        f"Result:   ALL {total} STEPS PASSED",
                        f"Duration: {elapsed}s ({elapsed // 60}m{elapsed % 60:02d}s)",
                        f"Log:      {self.ctx.log_path}",
                        f"{SOURCES_LINE}{self.recorded_sources}",
                        f"{TREE_LINE}{self._tree_at_the_end()}",
                        "Use this log as the falsifiable evidence behind any 'all "
                        + "gates' claim.",
                    ]
                ),
            )
            self.log_fh.close()
            return 0
        self._tee_err("")
        self._tee_err(
            f"═══ CI FAILED — of {total} steps, {len(ran) - len(failures)} passed, "
            + f"{len(failures)} failed, {len(not_run)} not run ═══",
        )
        if failures:
            self._tee_err(f"Failed:   {', '.join(failures)}")
        if not_run:
            self._tee_err(
                "Not run:  " + ", ".join(f"{step.name} (needs {step.needs})" for step in not_run)
            )
        self._tee_err(f"Full log: {self.ctx.log_path}")
        self.log_fh.close()
        return 1


def _untracked_refusal(repo_root: Path) -> Prose | None:
    """Name each file git neither tracks nor ignores, or None when there is none.

    The gates that read git's list of files pass over such a file, so a local
    run beside one would vouch for less than it seems to.
    """
    untracked = untracked_files(repo_root)
    if untracked is None:
        return Prose(
            "run-ci: git cannot list the files it neither tracks nor ignores, so the run"
            + " cannot say what its gates read\n"
        )
    if not untracked:
        return None
    # Git lists a repository inside the checkout as its directory, with a
    # trailing slash, and never lists its files; marking it would stage it as
    # an embedded repository.
    named = "".join(
        f"  {path} is a repository of its own: ignore it (.git/info/exclude) or remove it\n"
        if path.endswith("/")
        else f"  {path}\n"
        for path in untracked
    )
    has_files = any(not path.endswith("/") for path in untracked)
    return Prose(
        "run-ci: git neither tracks nor ignores these files, so no gate that reads"
        + " git's list of files reads them:\n"
        + named
        + (
            "Mark each file for the index with `git add -N <path>`, or remove it, and run"
            + " again.\n"
            if has_files
            else ""
        )
    )


def main(argv: list[str] | None = None) -> int:
    """Run the full offline CI sweep, returning the process exit code."""
    opts = _run_ci_options.parse_args(argv)
    repo_root = _git_root()
    os.chdir(repo_root)
    try:
        ctx = RunContext.discover(repo_root)
    except UnusableRecordsDirError as exc:
        _ = sys.stderr.write(f"run-ci: {exc}\n")
        return 2
    refusal = None if is_ci() else _untracked_refusal(repo_root)
    if refusal is not None:
        _ = sys.stderr.write(refusal)
        return 2
    runner = Runner(opts, ctx)
    cabal = ["cabal", "run", "shake", "--"]

    # Register every step into its toolchain lane (no execution yet), then run:
    # build first, then the lanes — serial by default, concurrently under
    # --parallel — with deterministic teeing and fail-loud aggregation.  The
    # step catalog lives in tools/_ci_steps.py (the part of the sweep that grows).
    register_all_steps(runner, cabal, opts)
    if opts.fast:
        # Restrict to the compile-free static allowlist and drop everything else
        # (including the `build` prereq — no FAST step needs it).  A pure subset
        # filter: no step's command changes, so the commit-time gate can never
        # drift from the pre-push definition of the same check.
        missing = runner.restrict_to(FAST_STEPS)
        if missing:
            # A FAST_STEPS name that no longer resolves to a registered step is a
            # rename drift — fail loudly rather than silently skip a gate.
            drift = ", ".join(missing)
            msg = f"run_ci --fast: FAST_STEPS names not in the registry (rename drift?): {drift}\n"
            sys.stderr.write(msg)
            return 2
    if opts.only_lanes:
        refusal = runner.restrict_to_lanes(opts.only_lanes)
        if refusal is not None:
            sys.stderr.write(f"run_ci --lanes: {refusal}\n")
            return 2
    return runner.run()


if __name__ == "__main__":
    sys.exit(main())
