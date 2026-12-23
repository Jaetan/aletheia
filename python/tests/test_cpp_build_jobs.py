# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Every build of the C++ binding says how many units it compiles at once.

``cmake --build`` told no count compiles one unit at a time, whatever the
machine holds, and told ``--parallel`` alone it starts every compile that is
ready, whatever memory they take.  Python code takes the count from
``tools._resources.cpp_build_jobs``; a shell command spells the same count, and
the cap it holds is the one that function has.
"""

from __future__ import annotations

import os
import re
from pathlib import Path
from typing import NewType

import pytest
from _ci_runner import ci_runner

from tools._ci_steps import register_all_steps
from tools._common import CommandWord, RelPath
from tools._resources import CPP_BUILD_JOBS_CAP, BuildJobs, cpp_build_jobs
from tools.bundle_validate import cpp_consumer_build_command
from tools.coverage_run import CPP_BUILD_COMMAND
from tools.mutation_cpp import cpp_build_command

# How many CPUs a process was given.
CpuCount = NewType("CpuCount", int)

_REPO = Path(__file__).resolve().parents[2]
_BUILD = "cmake --build"
# The count as a shell spells it: the CPUs the command was given, up to the cap.
_SHELL_COUNT = (
    f'--parallel "$(($(nproc) < {CPP_BUILD_JOBS_CAP} ? $(nproc) : {CPP_BUILD_JOBS_CAP}))"'
)
# Where a build of the binding is spelled for a shell to run.
_SHELL_FILES = (".github/workflows/*.yml", "Dockerfile*", "benchmarks/*.sh", "tools/*.sh")


def _shell_files() -> list[RelPath]:
    """Return each shell script, workflow and image that builds the binding."""
    files = sorted(file for pattern in _SHELL_FILES for file in _REPO.glob(pattern))
    return [
        RelPath(file.relative_to(_REPO).as_posix())
        for file in files
        if _BUILD in file.read_text(encoding="utf-8")
    ]


@pytest.mark.parametrize(
    ("given", "jobs"),
    [
        (CpuCount(1), BuildJobs(1)),
        (CpuCount(3), BuildJobs(3)),
        (CpuCount(24), CPP_BUILD_JOBS_CAP),
    ],
)
def test_the_count_is_the_cpus_given_up_to_the_cap(
    monkeypatch: pytest.MonkeyPatch, given: CpuCount, jobs: BuildJobs
) -> None:
    """A build compiles one unit for each CPU it was given, and no more than its memory allows."""
    monkeypatch.setattr(os, "process_cpu_count", lambda: given)
    assert cpp_build_jobs() == jobs


@pytest.mark.parametrize("file", _shell_files())
def test_each_build_a_shell_runs_carries_the_count(file: RelPath) -> None:
    """A command building the binding in a script, a workflow or an image spells the count."""
    text = re.sub(r"\\\n\s*", "", (_REPO / file).read_text(encoding="utf-8"))
    lines = [line.strip() for line in text.splitlines() if _BUILD in line]
    commands = [line for line in lines if not line.startswith("#")]
    assert commands, f"{file} names a build in a comment alone"
    assert [line for line in commands if _SHELL_COUNT not in line] == []


def test_each_build_the_sweep_runs_carries_the_count(tmp_path: Path) -> None:
    """The test tree's build and both sanitizer trees' take the count of the one function."""
    runner = ci_runner(tmp_path)
    register_all_steps(runner, ["cabal", "run", "shake", "--"], runner.opts)
    builds = {step.name: str(step.cmd) for step in runner.registered_steps if _BUILD in step.cmd}
    assert set(builds) == {"cpp build", "ubsan ctest", "asan ctest"}
    count = f" --parallel {cpp_build_jobs()}"
    assert [name for name, command in builds.items() if count not in command] == []


@pytest.mark.parametrize(
    "command",
    [
        pytest.param(cpp_build_command("cmake", Path("tree")), id="mutation"),
        pytest.param(cpp_consumer_build_command("cmake", Path("tree")), id="bundle consumer"),
        pytest.param(CPP_BUILD_COMMAND, id="coverage"),
    ],
)
def test_each_build_a_tool_runs_carries_the_count(command: list[CommandWord]) -> None:
    """The mutation, bundle and coverage builds take the count of the one function."""
    assert command[command.index(CommandWord("--parallel")) + 1] == str(cpp_build_jobs())
