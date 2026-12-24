# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""A benchmark leg always reports, and measures only what its diff can move.

``load scaling`` is a check the ``main`` ruleset requires, so ``benchmark.yml``
carries no path filter (``test_doc_only_path_exemption`` holds that): a workflow
a filter skips reports nothing, and a required check nothing reports holds a
pull request pending.  Each leg asks ``tools.benchmark_scope`` instead, which
reads the diff through the mutation runner's own ``bindings_in_scope`` with the
benchmark's global paths, and gates its toolchain, its measuring and its gate
on the answer.

Held here: what the question answers for each kind of diff, fed as the paths
git names to the one reading the question asks; that the answer lands where
the workflow reads it; and the workflow's side, the steps that run whatever
the answer, the reading of the variable that measures when no answer arrived,
and the question asked once, before anything it gates.
"""

from __future__ import annotations

import re
from pathlib import Path
from types import SimpleNamespace
from typing import TYPE_CHECKING, NotRequired, TypedDict, cast

import pytest
import yaml
from _loaded_tools import ModuleName, loaded_tools
from _processes import CommandWord

from tools import _branch_diff, benchmark_scope
from tools._common import RelPath

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Sequence

_WORKFLOW = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "benchmark.yml"
_QUESTION_STEP = Prose("Does this diff move a measurement?")
_NOTHING_STEP = Prose("Nothing to measure on this diff")

# What a leg runs whatever its scope: the steps that reach the decision, the
# reading of the preparation's result among them, and the one that prints
# whatever was measured.  Everything else installs, builds,
# measures, gates or uploads, and reads the decision.
_UNGATED_STEPS = (
    Prose("Checkout (full history, for the diff the scope reads)"),
    Prose("Set up Python 3.14.10"),
    Prose("The preparation succeeded"),
    Prose("Ensure a local `main` ref for `git diff main...HEAD`"),
    Prose("Create the dev venv (python/.venv) with aletheia installed"),
    _QUESTION_STEP,
    Prose("Print the result JSON"),
)

# A workflow step, by the keys read here; `if` is a keyword, hence the call form.
# Every step of this workflow is named.
_Step = TypedDict(
    "_Step",
    {
        "name": Prose,
        "if": NotRequired[Prose],
        "run": NotRequired[Prose],
        "uses": NotRequired[Prose],
    },
)


class _Job(TypedDict):
    """The one job of the workflow, by the key read here."""

    steps: list[_Step]


class _Jobs(TypedDict):
    """The workflow's jobs."""

    benchmark: _Job


class _Workflow(TypedDict):
    """The workflow, by the key read here."""

    jobs: _Jobs


def _steps() -> list[_Step]:
    workflow = cast("_Workflow", yaml.safe_load(_WORKFLOW.read_text(encoding="utf-8")))
    return workflow["jobs"]["benchmark"]["steps"]


def _condition(step: _Step) -> Prose:
    return step.get("if", Prose(""))


def _reads_the_scope(step: _Step) -> bool:
    return benchmark_scope.MEASURES_VAR in _condition(step)


def test_the_steps_a_leg_runs_whatever_its_scope_are_the_ones_that_decide_and_print() -> None:
    """Every other step reads the decision; a step with no condition costs every leg its minutes."""
    ungated = tuple(step["name"] for step in _steps() if not _reads_the_scope(step))
    assert ungated == _UNGATED_STEPS


def test_the_scope_is_read_the_way_an_absent_answer_measures() -> None:
    """`!= '0'` measures when no answer arrived; `== '1'` would pass a required check unmeasured."""
    for step in _steps():
        if not _reads_the_scope(step) or step["name"] == _NOTHING_STEP:
            continue
        condition = _condition(step)
        assert f"{benchmark_scope.MEASURES_VAR} != '0'" in condition, f"{step['name']}: {condition}"


def test_a_leg_that_measures_nothing_says_so() -> None:
    """The one step on the other side of the answer: a green check says why nothing was measured."""
    step = next(step for step in _steps() if step["name"] == _NOTHING_STEP)
    assert _condition(step) == f"env.{benchmark_scope.MEASURES_VAR} == '0'"


def test_a_cache_save_reads_the_scope_its_restore_read() -> None:
    """A skipped restore reports no cache hit, which reads as a miss and saves an empty tree."""
    saves = [step for step in _steps() if step.get("uses", "").startswith("actions/cache/save")]
    assert saves, "the leg saves no cache"
    for step in saves:
        assert "cache-" in _condition(step), f"{step['name']} ignores its restore's outcome"
        assert _reads_the_scope(step), f"{step['name']} saves whatever the scope"


def test_the_leg_asks_once_and_before_anything_it_gates() -> None:
    """One decision, taken ahead of every step that reads it."""
    names = [step["name"] for step in _steps()]
    asking = [step["name"] for step in _steps() if "tools.benchmark_scope" in step.get("run", "")]
    assert asking == [_QUESTION_STEP]
    first_gated = min(names.index(step["name"]) for step in _steps() if _reads_the_scope(step))
    assert names.index(_QUESTION_STEP) < first_gated, f"{names[first_gated]} runs first"


# The reading the question asks: the branch's commits against ``main``, by name.
_DIFF_WORDS = (CommandWord("diff"), CommandWord("--name-only"), CommandWord("main...HEAD"))


def _diff_naming(monkeypatch: pytest.MonkeyPatch, changed: tuple[RelPath, ...]) -> None:
    """Make the diff reading name ``changed``, the words it asks git with pinned."""

    def fake_run_capture(argv: Sequence[CommandWord]) -> SimpleNamespace:
        if tuple(argv[-3:]) == _DIFF_WORDS:
            return SimpleNamespace(returncode=0, stdout="".join(f"{rel}\n" for rel in changed))
        # The work tree's questions, as a checkout holding nothing beyond HEAD answers them.
        return SimpleNamespace(returncode=0, stdout="")

    monkeypatch.setattr(_branch_diff, "run_capture", fake_run_capture)


# Diffs no leg measures on: documentation, and a gate no leg runs.
_UNMEASURED: tuple[tuple[RelPath, ...], ...] = (
    (RelPath("README.md"), RelPath("docs/development/BENCHMARKS.md")),
    (RelPath("tools/check_spdx_headers.py"),),
)

# Diffs every leg measures on: the kernel, each binding, the harness, its
# schema check, the instruction count, its gate, this question, the diff
# reading it asks, the workflow.
_MEASURED: tuple[tuple[RelPath, ...], ...] = (
    (RelPath("src/Aletheia/DBC/Validator/Checks.agda"),),
    (RelPath("haskell-shim/src/AletheiaFFI.hs"),),
    (RelPath("shake/Rules/Library.hs"),),
    (RelPath("python/benchmarks/scaling.py"),),
    (RelPath("go/aletheia/client.go"),),
    (RelPath("cpp/src/client.cpp"),),
    (RelPath("rust/src/backend.rs"),),
    (RelPath("benchmarks/run_all.sh"),),
    (RelPath("tools/check_bench_schema.py"),),
    (RelPath("tools/benchmark_budgets.py"),),
    (RelPath("tools/benchmark_gate.py"),),
    (RelPath("tools/benchmark_instructions.py"),),
    (RelPath("tools/benchmark_scope.py"),),
    (RelPath("tools/mutation_run.py"),),
    (RelPath("tools/_branch_diff.py"),),
    (RelPath("tools/_documents.py"),),
    (RelPath(".github/workflows/benchmark.yml"),),
)


@pytest.mark.parametrize("changed", _UNMEASURED)
def test_a_branch_that_can_move_no_measurement_measures_nothing(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, changed: tuple[RelPath, ...]
) -> None:
    """A change outside the kernel, the bindings and the benchmark's own files skips the leg."""
    monkeypatch.delenv("ALETHEIA_MUTATION_NO_DIFF_SCOPE", raising=False)
    _diff_naming(monkeypatch, changed)
    assert not benchmark_scope.lane_measures(tmp_path)


def _measuring_programs() -> list[ModuleName]:
    """Return the tools a leg runs where its diff can move a measurement."""
    gated = "\n".join(step.get("run", "") for step in _steps() if _reads_the_scope(step))
    return [ModuleName(found[1]) for found in re.finditer(r"-m (tools\.\w+)", gated)]


@pytest.mark.process(
    "a fresh interpreter binds only what the programs import; this one holds every test's imports"
)
def test_a_branch_that_changes_a_module_a_measuring_program_loads_measures(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The lane's paths cover each module its programs run on, read from what they import."""
    monkeypatch.delenv("ALETHEIA_MUTATION_NO_DIFF_SCOPE", raising=False)
    programs = _measuring_programs()
    assert ModuleName("tools.benchmark_gate") in programs
    loaded = loaded_tools(*programs)
    assert RelPath("tools/benchmark_gate.py") in loaded
    unmeasured: list[RelPath] = []
    for module in loaded:
        _diff_naming(monkeypatch, (module,))
        if not benchmark_scope.lane_measures(tmp_path):
            unmeasured.append(module)
    assert not unmeasured


@pytest.mark.parametrize("changed", _MEASURED)
def test_a_branch_that_can_move_a_measurement_measures(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, changed: tuple[RelPath, ...]
) -> None:
    """The kernel, a binding, the harness, its gate and this question each measure."""
    monkeypatch.delenv("ALETHEIA_MUTATION_NO_DIFF_SCOPE", raising=False)
    _diff_naming(monkeypatch, changed)
    assert benchmark_scope.lane_measures(tmp_path)


def test_a_branch_with_no_diff_measures(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """``main`` itself, after a merge, measures: the diff scope reads no change as everything."""
    monkeypatch.delenv("ALETHEIA_MUTATION_NO_DIFF_SCOPE", raising=False)
    _diff_naming(monkeypatch, ())
    assert benchmark_scope.lane_measures(tmp_path)


@pytest.mark.parametrize("measures", [False, True])
def test_the_answer_is_written_where_the_workflow_reads_it(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, *, measures: bool
) -> None:
    """The decision lands in the file GITHUB_ENV names, appended, as one assignment."""

    def decide(_repo_root: Path) -> bool:
        return measures

    monkeypatch.setattr(benchmark_scope, "lane_measures", decide)
    monkeypatch.setattr("sys.argv", ["benchmark_scope"])
    env_file = tmp_path / "github.env"
    _ = env_file.write_text("EXISTING=kept\n", encoding="utf-8")
    monkeypatch.setenv("GITHUB_ENV", str(env_file))
    assert benchmark_scope.main() == 0
    assert env_file.read_text(encoding="utf-8") == (
        f"EXISTING=kept\n{benchmark_scope.MEASURES_VAR}={int(measures)}\n"
    )
