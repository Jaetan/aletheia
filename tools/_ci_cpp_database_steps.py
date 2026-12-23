# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The sweep's steps reading a compile database of the C++ binding.

They run in three lanes, each first configuring a tree of its own and never
building it (``tools/_cpp_trees.py``): ``cpp-lint`` holds clang-tidy, the check
of what its database covers and the rules matched on the syntax tree,
``cpp-locals`` the gate on the locals that compile as const and are not, and
``cpp-database`` the reply-place gate and its tests.

Every tree is configured by one line, the test build's: a database names what
the test build compiles only while its tree is configured alike, which
python/tests/test_ci_step_commands.py holds by reading these steps whole.  Each
tree loses its cache before that line, so an option a configure run by hand gave
it, or an environment its first configure read, does not outlast the sweep.
Each configure is a step of its own, which every step reading the database
needs, so a finding of one of them stops none of the others.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from tools._common import CPP_COMPILERS, CPP_DATABASE_TESTS, GateName
from tools._cpp_trees import (
    DATABASE_LANE,
    DATABASE_TREE,
    LINT_LANE,
    LINT_TREE,
    LOCALS_LANE,
    LOCALS_TREE,
)
from tools._resources import cpu_budget

if TYPE_CHECKING:
    from tools._cpp_trees import CppTree
    from tools._run_ci_options import LaneName
    from tools.run_ci import Runner

LINT_CONFIGURE_STEP = GateName("clang-tidy configure")
LOCALS_CONFIGURE_STEP = GateName("cpp-locals configure")
DATABASE_CONFIGURE_STEP = GateName("cpp-database configure")


def register_database_steps(runner: Runner) -> None:
    """Register the three lanes, each its configure first."""
    _register_lint_lane(runner)
    _register_locals_lane(runner)
    _register_database_lane(runner)


def _register_configure(runner: Runner, step: GateName, tree: CppTree, lane: LaneName) -> None:
    """Register the configure of a tree the steps after it in its lane read."""
    runner.step(
        step,
        f"rm -f {tree}/CMakeCache.txt && cmake -B {tree} {CPP_COMPILERS} > /dev/null",
        cwd=runner.repo_root / "cpp",
        lane=lane,
    )


def _register_lint_lane(runner: Runner) -> None:
    """Register clang-tidy, its coverage check and the rules matched on the syntax tree."""
    _register_configure(runner, LINT_CONFIGURE_STEP, LINT_TREE, LINT_LANE)
    # clang-tidy (AGENTS.md § lint gates, mandatory) lints every unit the
    # binding compiles, the compile database being the one source of which
    # those are.  The three path regexes scope the run to our own sources,
    # leaving out the fetched ones; the tests carry their own configuration,
    # which inherits cpp/.clang-tidy and disables only what Catch2's macros
    # generate, and the benchmarks pass the root configuration with nothing
    # disabled on their account.  run-clang-tidy alone starts one job per CPU
    # of the machine, whatever CPUs the sweep was given, so it is told the step
    # budget iwyu takes.
    runner.step(
        "clang-tidy",
        f"run-clang-tidy-23 -j {cpu_budget()} -quiet -p {LINT_TREE}"
        + " cpp/src/ cpp/tests/ cpp/benchmarks/",
        cwd=runner.repo_root / "cpp",
        lane=LINT_LANE,
        needs=(LINT_CONFIGURE_STEP,),
    )
    # The coverage guard: every source clang-tidy is pointed at, the fuzz
    # targets aside, must appear in the compile database, so a source someone
    # forgets to wire into a CMake target fails CI rather than being silently
    # unbuilt and unlinted (run-clang-tidy only lints compiled units), and must
    # compile at the project's standard, so a target linking neither the library
    # nor a dependency carrying it cannot fall back to the compiler's default.
    runner.step(
        "check-clang-tidy-coverage",
        [runner.python, "-m", "tools.check_clang_tidy_coverage"],
        cwd=runner.repo_root,
        lane=LINT_LANE,
        needs=(LINT_CONFIGURE_STEP,),
    )
    # The rules matched on the C++ AST, in one parse of each unit: the
    # type-deduction ratchet (AGENTS/cpp.md cat 34, every declaration whose
    # initializer already fixes its type is written auto or is a row in
    # docs/CPP_RESTATED_TYPES.yaml) and the checked reads (cat 24, the library
    # reads no state a check has ruled out but in its checked form).
    runner.step(
        "check-cpp-ast",
        [runner.python, "-m", "tools.check_cpp_ast"],
        cwd=runner.repo_root,
        lane=LINT_LANE,
        needs=(LINT_CONFIGURE_STEP,),
    )


def _register_locals_lane(runner: Runner) -> None:
    """Register the gate on the locals that compile as const and are not (AGENTS/cpp.md cat 5).

    ``misc-const-correctness`` passes over them.  Each one clang-query lists is
    declared const in an overlaid copy and syntax-checked with its unit's
    command; the gate compiles, so it is told the step budget clang-tidy takes.
    """
    _register_configure(runner, LOCALS_CONFIGURE_STEP, LOCALS_TREE, LOCALS_LANE)
    runner.step(
        "check-cpp-const-locals",
        [runner.python, "-m", "tools.check_cpp_const_locals", "--jobs", str(cpu_budget())],
        cwd=runner.repo_root,
        lane=LOCALS_LANE,
        needs=(LOCALS_CONFIGURE_STEP,),
    )


def _register_database_lane(runner: Runner) -> None:
    """Register the reply-place gate and its tests.

    The gate reads the C++ binding with the flags its tree's database compiles
    it with, and so do the tests of its C++ reader, and the tests of the Go and
    Rust readers that run the gate whole.
    """
    _register_configure(runner, DATABASE_CONFIGURE_STEP, DATABASE_TREE, DATABASE_LANE)
    runner.step(
        "check-limits-parity",
        [runner.python, "-m", "tools.check_limits_parity"],
        cwd=runner.repo_root,
        lane=DATABASE_LANE,
        needs=(DATABASE_CONFIGURE_STEP,),
    )
    runner.step(
        "pytest (C++ compile database)",
        [runner.python, "-m", "pytest", *CPP_DATABASE_TESTS, "--hypothesis-profile=ci"],
        cwd=runner.repo_root / "python",
        lane=DATABASE_LANE,
        needs=(DATABASE_CONFIGURE_STEP,),
    )
