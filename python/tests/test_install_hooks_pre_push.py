# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""What the pre-push hook ``tools/install_hooks.py`` renders does with a push.

It allows a push once a sweep of each pushed tree passed, asking the evidence
tool first and sweeping only when none is on record.
"""

from __future__ import annotations

import importlib.util
import io
import subprocess
import sys
import types
from enum import Enum
from typing import TYPE_CHECKING, NamedTuple, NewType, TypedDict, Unpack, cast

import pytest
from _hook_runs import GitDone, GitOutput, HookRun, ToolDone, ToolOutput, TopLevel, run_main

from tools.install_hooks import PRE_PUSH_BODY

if TYPE_CHECKING:
    from collections.abc import Callable
    from pathlib import Path

    from _processes import CommandWord

    from aletheia.common_types import ExitStatus


class Evidence(Enum):
    """What the evidence tool answers when the hook asks about the pushed commits."""

    RECORDED = "a sweep of the pushed tree is on record before the push"
    AFTER_SWEEP = "the hook's own sweep records the pushed tree"
    NEVER = "no sweep ever records the pushed tree, as for a dirty working tree"


class SweepEnd(Enum):
    """How the hook's own sweep ends: the runner's exit status."""

    PASSES = 0
    FAILS = 1
    REFUSES_TO_START = 2


# The ref lines git hands a pre-push hook on stdin, a file the hook runs, and
# the commits one question to the evidence tool named.
RefLines = NewType("RefLines", str)
ToolFile = NewType("ToolFile", str)
Question = NewType("Question", str)


class _RunOptions(TypedDict, total=False):
    """The keywords the hook passes ``subprocess.run``: the fake reads ``input`` alone."""

    cwd: TopLevel
    capture_output: bool
    text: bool
    check: bool
    input: RefLines


class PushedHook(NamedTuple):
    """A pre-push hook loaded with its tools faked, and what they were asked."""

    main: Callable[[], ExitStatus]
    asked: list[Question]
    sweeps: list[list[CommandWord]]
    tagged: list[RefLines]


def _load_pre_push(tmp_path: Path) -> types.ModuleType:
    """Import the rendered pre-push body as a module and return it.

    The body guards ``main`` behind ``__main__``, so importing it runs nothing
    and yields a module whose names a test can patch.
    """
    script = tmp_path / "pre_push.py"
    script.write_text(PRE_PUSH_BODY, encoding="utf-8")
    spec = importlib.util.spec_from_file_location("aletheia_pre_push_under_test", script)
    assert spec is not None
    assert spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _faked_push(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    evidence: Evidence,
    *,
    sweep: SweepEnd = SweepEnd.PASSES,
    tags_refused: bool = False,
) -> PushedHook:
    """Load the pre-push hook with git and its two tools answered in-process.

    The hook's own ``subprocess`` name is patched: git names ``tmp_path`` as
    the work tree's root, the evidence tool answers as ``evidence`` says and
    writes down, one question per entry, the commits it was asked about, and
    the sweep ends as ``sweep`` says and writes down that it ran; the release
    tool writes down the ref lines it was handed and refuses when
    ``tags_refused`` says so. The tool files are planted empty because the hook
    looks for each before it runs it.
    """
    hook = _load_pre_push(tmp_path)
    (tmp_path / "tools").mkdir()
    for tool in ("__init__.py", "run_ci.py", "sweep_evidence.py", "go_release.py"):
        (tmp_path / "tools" / tool).write_text("", encoding="utf-8")
    asked: list[Question] = []
    sweeps: list[list[CommandWord]] = []
    tagged: list[RefLines] = []

    def fake_run(args: list[CommandWord], **options: Unpack[_RunOptions]) -> GitDone | ToolDone:
        if args[1:4] == ["-m", "tools.go_release", "check-tags"]:
            tagged.append(options.get("input", RefLines("")))
            return subprocess.CompletedProcess(
                args, int(tags_refused), ToolOutput(""), ToolOutput("")
            )
        if args == ["git", "rev-parse", "--show-toplevel"]:
            return subprocess.CompletedProcess(
                args, 0, GitOutput(str(tmp_path) + "\n"), GitOutput("")
            )
        if args[1:3] == ["-m", "tools.sweep_evidence"]:
            asked.append(Question(" ".join(args[3:])))
            recorded = evidence is Evidence.RECORDED or (
                evidence is Evidence.AFTER_SWEEP and bool(sweeps)
            )
            return subprocess.CompletedProcess(
                args, int(not recorded), ToolOutput(""), ToolOutput("")
            )
        assert args[1:4] == ["-m", "tools.run_ci", "--parallel"], args
        sweeps.append(args)
        return subprocess.CompletedProcess(args, sweep.value, ToolOutput(""), ToolOutput(""))

    monkeypatch.setattr(hook, "subprocess", types.SimpleNamespace(run=fake_run))
    return PushedHook(cast("Callable[[], ExitStatus]", hook.main), asked, sweeps, tagged)


def _push(faked: PushedHook, refs: RefLines, monkeypatch: pytest.MonkeyPatch) -> HookRun:
    """Run the faked hook's ``main`` as git would, with ``refs`` on its stdin."""
    monkeypatch.setattr(sys, "stdin", io.StringIO(refs))
    return run_main(faked.main)


_PUSHED = "a" * 40
_OTHER = "b" * 40
_REFS = RefLines(
    "".join(
        [
            f"refs/heads/b {_PUSHED} refs/heads/b {'0' * 40}\n",
            f"refs/tags/t {_OTHER} refs/tags/t {'0' * 40}\n",
        ]
    )
)


# What the hook writes when it starts its own sweep, before the sweep answers.
_SWEEP_STARTS = (
    "pre-push: running the offline CI sweep (parallel lanes)...\n"
    + "pre-push: run the sweep before pushing, so the connection does not idle\n"
    + "pre-push: skip with `git push --no-verify` if needed\n\n"
)


def test_pre_push_allows_at_once_a_push_whose_trees_passed_a_recorded_sweep(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """With every pushed ref's tree on record, the push goes without a sweep."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.RECORDED)
    done = _push(faked, _REFS, monkeypatch)
    assert done.returncode == 0, done.stderr
    assert faked.asked == [f"{_PUSHED} {_OTHER}"]
    assert not faked.sweeps
    assert "push allowed" in done.stderr


def test_pre_push_sweeps_then_allows_once_its_sweep_records_the_pushed_tree(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A tree no sweep covers makes the hook sweep, then ask again before it allows."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.AFTER_SWEEP)
    done = _push(faked, _REFS, monkeypatch)
    assert done.returncode == 0, done.stderr
    assert len(faked.sweeps) == 1
    assert faked.asked == [f"{_PUSHED} {_OTHER}"] * 2
    assert "push allowed" in done.stderr


def test_pre_push_refuses_when_its_sweep_passed_on_another_tree(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A passing sweep of a working tree that is not the pushed one allows nothing."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.NEVER)
    done = _push(faked, _REFS, monkeypatch)
    assert done.returncode == 1, done.stderr
    assert len(faked.sweeps) == 1
    assert len(faked.asked) == 2
    assert done.stderr == _SWEEP_STARTS + (
        "\npre-push: the sweep passed on the working tree, which is not the tree\n"
        + "pre-push: being pushed, so the push is refused.  Commit or stash what differs,\n"
        + "pre-push: then re-push.\n"
    )


def test_pre_push_refuses_a_failed_sweep_and_points_at_its_log(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A failed sweep refuses the push and sends the reader to the records directory."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.NEVER, sweep=SweepEnd.FAILS)
    done = _push(faked, _REFS, monkeypatch)
    assert done.returncode == 1, done.stderr
    assert len(faked.sweeps) == 1
    assert faked.asked == [f"{_PUSHED} {_OTHER}"]
    assert "CI sweep failed" in done.stderr
    lines = done.stderr.splitlines()
    assert "pre-push: the sweep's log is in the records directory that" in lines
    assert "pre-push: `python/.venv/bin/python -m tools._records` prints;" in lines
    assert "pre-push: review it, fix issues, re-push." in lines


def test_pre_push_refuses_a_sweep_that_refused_to_start_and_points_at_no_log(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A runner that refuses before its first step has printed why, so no log is named."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.NEVER, sweep=SweepEnd.REFUSES_TO_START)
    done = _push(faked, _REFS, monkeypatch)
    assert done.returncode == 1, done.stderr
    assert len(faked.sweeps) == 1
    assert faked.asked == [f"{_PUSHED} {_OTHER}"]
    assert done.stderr == _SWEEP_STARTS + (
        "\npre-push: the sweep refused to start (its reason is above), push refused.\n"
    )


def test_pre_push_allows_a_deletion_which_pushes_no_commit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A ref line whose local id is all zeros deletes a remote ref and needs no sweep."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.NEVER)
    done = _push(faked, RefLines(f"(delete) {'0' * 40} refs/heads/b {_PUSHED}\n"), monkeypatch)
    assert done.returncode == 0, done.stderr
    assert not faked.asked
    assert not faked.sweeps


@pytest.mark.parametrize("tool", [ToolFile("run_ci.py"), ToolFile("sweep_evidence.py")])
def test_pre_push_refuses_when_a_tool_it_runs_is_missing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, tool: ToolFile
) -> None:
    """Without the sweep or its evidence the hook cannot vouch for the push, so it refuses."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.RECORDED)
    (tmp_path / "tools" / tool).unlink()
    done = _push(faked, _REFS, monkeypatch)
    assert done.returncode == 1, done.stderr
    assert f"{tool} not found" in done.stderr
    assert not faked.asked
    assert not faked.sweeps


def test_pre_push_hands_the_release_tool_every_ref_line_and_heeds_its_no(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A push sending a tag gives tools/go_release.py git's lines; its refusal ends the push."""
    faked = _faked_push(tmp_path, monkeypatch, Evidence.RECORDED, tags_refused=True)
    done = _push(faked, _REFS, monkeypatch)
    assert done.returncode == 1, done.stderr
    assert faked.tagged == [_REFS]
    assert not faked.asked
