# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""A push asks for a passing sweep of its exact tree, and only a full, held one counts.

``tools/sweep_evidence.py`` names the tree of the tracked content a sweep saw,
and finds the finished log that vouches for a commit's tree.  Each case that
names a tree builds a scratch repository, so the trees are git's own ids for
real content: a committed tree is the one the clean working tree names, an
edit moves it even where its stat data matches the indexed file's, an
untracked file leaves no tree to name, and a log vouches only when its header
and its summary name the tree and its summary says every step passed.  The
command's exit is read over trees named in git's place, with the logs in the
records directory ``tools._records`` names.
"""

from __future__ import annotations

import os
import sys
from typing import TYPE_CHECKING, NewType

import pytest
from _git_repo import commit, git

from tools._common import EnvName, EnvValue, RelPath
from tools._records import records_dir
from tools.check_gate_claim import LogLine
from tools.sweep_evidence import (
    FOUND,
    MISSING,
    TREE_LINE,
    TREE_MOVED,
    TREE_UNRECORDED_UNTRACKED,
    UNREADABLE,
    Revision,
    TreeId,
    evidence_for,
    main,
    recorded_tree,
    tree_of,
    untracked_files,
    worktree_tree,
)

if TYPE_CHECKING:
    from pathlib import Path

    from aletheia.common_types import Prose

# A sweep log's file name.
LogName = NewType("LogName", str)

_PASSED = LogLine("Result:   ALL 3 STEPS PASSED")
# 2001-09-09T01:46:40Z in nanoseconds, the one instant a case stamps its files
# with so that it reads no clock.
_INSTANT = 10**18
# Why each case that names a tree runs git over a planted repository.
_GIT_ANSWERS = (
    "tree ids, the index's stat cache, intent-to-add entries and what GIT_DIR and"
    + " GIT_INDEX_FILE select are git's own answers over real content"
)
_FAILED = LogLine("═══ CI FAILED — 1 step(s) failed: x ═══")
# The variable naming the records directory, spelled as the workflows set it.
_RECORDS_ENV = EnvName("ALETHEIA_CI_OUTPUT")


def _repo(tmp_path: Path) -> Path:
    """Build a repository with one tracked file, committed."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _ = git(repo, "init", "-q")
    _ = (repo / "a.txt").write_text("one\n", encoding="utf-8")
    _ = commit(repo, "base")
    return repo


def _log(log_dir: Path, name: LogName, header: LogLine, summary: LogLine, verdict: LogLine) -> None:
    """Write a finished sweep log with the header, summary tree and verdict given."""
    log_dir.mkdir(parents=True, exist_ok=True)
    text = "\n".join(
        [
            "═══ Aletheia offline CI sweep ═══",
            f"{TREE_LINE}{header}",
            "─── a step ───",
            "═══ CI summary ═══",
            verdict,
            f"{TREE_LINE}{summary}",
            "",
        ]
    )
    _ = (log_dir / name).write_text(text, encoding="utf-8")


@pytest.mark.process(_GIT_ANSWERS)
def test_a_clean_working_tree_names_the_commit_s_tree(tmp_path: Path) -> None:
    """With nothing edited, the tracked content is exactly HEAD's tree."""
    repo = _repo(tmp_path)
    assert worktree_tree(repo) == tree_of(Revision("HEAD"), repo)


@pytest.mark.process(_GIT_ANSWERS)
def test_an_edit_names_the_tree_its_commit_will_have(tmp_path: Path) -> None:
    """An edited tracked file moves the tree to the one committing the edit makes."""
    repo = _repo(tmp_path)
    (repo / "a.txt").write_text("two\n", encoding="utf-8")
    edited = worktree_tree(repo)
    assert edited is not None
    assert edited != tree_of(Revision("HEAD"), repo)
    _ = commit(repo, "edit")
    assert edited == tree_of(Revision("HEAD"), repo)


@pytest.mark.process(_GIT_ANSWERS)
def test_a_rewrite_in_the_index_s_own_second_moves_the_tree(tmp_path: Path) -> None:
    """A rewrite whose stat data git cannot tell from the indexed file's is still read.

    The file is written, indexed and rewritten at its size all at one instant,
    the case git re-reads rather than trusts.  ``core.trustctime`` is off
    because ``os.utime`` cannot set a change time: the rewrite's is the
    clock's, and only with it ignored does every field git compares match the
    entry's whatever second the case runs in.
    """
    repo = tmp_path / "repo"
    repo.mkdir()
    _ = git(repo, "init", "-q")
    _ = git(repo, "config", "core.trustctime", "false")
    tracked = repo / "a.txt"
    _ = tracked.write_text("one\n", encoding="utf-8")
    os.utime(tracked, ns=(_INSTANT, _INSTANT))
    _ = commit(repo, "base")
    os.utime(repo / ".git" / "index", ns=(_INSTANT, _INSTANT))
    _ = tracked.write_text("two\n", encoding="utf-8")
    os.utime(tracked, ns=(_INSTANT, _INSTANT))
    tree = worktree_tree(repo)
    assert tree is not None
    assert git(repo, "show", f"{tree}:a.txt") == "two\n"


@pytest.mark.process(_GIT_ANSWERS)
def test_an_intent_added_file_is_in_the_tree_and_the_index_is_left_alone(tmp_path: Path) -> None:
    """A file added with ``-N`` is tracked, so its content is in; the real index does not move."""
    repo = _repo(tmp_path)
    (repo / "b.txt").write_text("new\n", encoding="utf-8")
    _ = git(repo, "add", "-N", "b.txt")
    staged = git(repo, "diff", "--cached", "--stat")
    tree = worktree_tree(repo)
    assert git(repo, "diff", "--cached", "--stat") == staged
    _ = commit(repo, "b")
    assert tree == tree_of(Revision("HEAD"), repo)


@pytest.mark.process(_GIT_ANSWERS)
def test_an_untracked_file_leaves_no_tree_to_vouch_for(tmp_path: Path) -> None:
    """A file no gate lists, which the build may still compile, makes the sweep vouch for none."""
    repo = _repo(tmp_path)
    (repo / "stray.txt").write_text("stray\n", encoding="utf-8")
    assert worktree_tree(repo) is None


@pytest.mark.process(_GIT_ANSWERS)
def test_the_untracked_files_are_those_git_neither_tracks_nor_ignores(tmp_path: Path) -> None:
    """A stray file is listed by its path in the repository, and an ignored one is not."""
    repo = _repo(tmp_path)
    _ = (repo / ".git" / "info" / "exclude").write_text("ci.log\n", encoding="utf-8")
    _ = (repo / "ci.log").write_text("a sweep's log\n", encoding="utf-8")
    (repo / "sub").mkdir()
    _ = (repo / "sub" / "stray.txt").write_text("stray\n", encoding="utf-8")
    assert untracked_files(repo) == [RelPath("sub/stray.txt")]


@pytest.mark.process(_GIT_ANSWERS)
def test_a_file_name_that_is_not_utf_8_is_listed_as_itself(tmp_path: Path) -> None:
    """A name's bytes are its own: one outside UTF-8 is listed, never a decoding error."""
    repo = _repo(tmp_path)
    name = os.fsdecode(b"caf\xe9")
    (repo / name).touch()
    assert untracked_files(repo) == [RelPath(name)]
    assert worktree_tree(repo) is None


@pytest.mark.process(_GIT_ANSWERS)
def test_a_nested_repository_is_listed_as_its_directory_and_a_plain_one_by_its_files(
    tmp_path: Path,
) -> None:
    """Git ends an entry with ``/`` only for a repository inside the checkout."""
    repo = _repo(tmp_path)
    _ = git(repo, "init", "-q", "inner")
    _ = (repo / "inner" / "b.txt").write_text("b\n", encoding="utf-8")
    (repo / "plain").mkdir()
    _ = (repo / "plain" / "x.txt").write_text("x\n", encoding="utf-8")
    assert untracked_files(repo) == [RelPath("inner/"), RelPath("plain/x.txt")]


@pytest.mark.process(_GIT_ANSWERS)
def test_a_directory_git_holds_no_repository_for_lists_no_untracked_files(tmp_path: Path) -> None:
    """Where git cannot list, the answer is None, never an empty list."""
    assert untracked_files(tmp_path) is None


@pytest.mark.process(
    "only git's own reading of an exclude rule decides that a file is ignored, not" + " untracked"
)
def test_an_ignored_file_is_no_untracked_one(tmp_path: Path) -> None:
    """A file git ignores, a sweep's own log among them, leaves the tree to vouch for."""
    repo = _repo(tmp_path)
    _ = (repo / ".git" / "info" / "exclude").write_text("ci.log\n", encoding="utf-8")
    _ = (repo / "ci.log").write_text("a sweep's log\n", encoding="utf-8")
    assert worktree_tree(repo) == tree_of(Revision("HEAD"), repo)


def test_a_log_vouches_only_for_a_full_passing_sweep_whose_tree_held(tmp_path: Path) -> None:
    """Header and summary must name the same tree, and the summary must say every step passed."""
    tree = TreeId("1" * 40)
    head = LogLine(tree)
    logs = tmp_path / "logs"
    _log(logs, LogName("held.log"), head, head, _PASSED)
    _log(logs, LogName("moved.log"), head, TREE_MOVED, _PASSED)
    _log(logs, LogName("failed.log"), head, head, _FAILED)
    _log(
        logs,
        LogName("untracked.log"),
        TREE_UNRECORDED_UNTRACKED,
        TREE_UNRECORDED_UNTRACKED,
        _PASSED,
    )
    assert recorded_tree(logs / "held.log") == tree
    assert recorded_tree(logs / "moved.log") is None
    assert recorded_tree(logs / "failed.log") is None
    assert recorded_tree(logs / "untracked.log") is None
    assert evidence_for(tree, logs) == logs / "held.log"
    assert evidence_for(TreeId("2" * 40), logs) is None
    assert evidence_for(tree, tmp_path / "absent") is None


@pytest.mark.process(_GIT_ANSWERS)
def test_a_hook_s_git_variables_do_not_turn_git_to_another_repository(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Under the GIT_DIR and GIT_INDEX_FILE a hook exports, the trees named are still ``repo``'s."""
    repo = _repo(tmp_path)
    expected = TreeId(git(repo, "rev-parse", "HEAD^{tree}").strip())
    other = tmp_path / "other"
    other.mkdir()
    _ = git(other, "init", "-q")
    _ = (other / "o.txt").write_text("other\n", encoding="utf-8")
    _ = commit(other, "other")
    monkeypatch.setenv("GIT_DIR", str(other / ".git"))
    monkeypatch.setenv("GIT_INDEX_FILE", str(other / ".git" / "index"))
    assert worktree_tree(repo) == expected
    assert tree_of(Revision("HEAD"), repo) == expected


def _command_in(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """Plant git's answers for the command: the checkout is ``tmp_path / "repo"``.

    HEAD names tree ``1…``, ``HEAD~1`` tree ``2…``, and any other revision none.
    """
    repo = tmp_path / "repo"
    trees = {Revision("HEAD"): TreeId("1" * 40), Revision("HEAD~1"): TreeId("2" * 40)}

    def toplevel(_start: Path | None = None) -> Path:
        return repo

    def tree_named(revision: Revision, _root: Path) -> TreeId | None:
        return trees.get(revision)

    monkeypatch.setattr("tools.sweep_evidence.git_toplevel", toplevel)
    monkeypatch.setattr("tools.sweep_evidence.tree_of", tree_named)
    return repo


def test_the_command_says_found_missing_or_unreadable_by_its_exit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """Every tree on record exits 0, a tree with no record 1, a revision git cannot name 2.

    The record is read beside the checkout, and the log that vouches is named by its path.
    """
    monkeypatch.delenv(_RECORDS_ENV, raising=False)
    records = records_dir(_command_in(tmp_path, monkeypatch), {})
    head = LogLine("1" * 40)
    _log(records, LogName("ci.log"), head, head, _PASSED)
    monkeypatch.setattr(sys, "argv", ["sweep_evidence", "HEAD"])
    assert main() == FOUND
    assert (
        capsys.readouterr().out
        == f"sweep-evidence: HEAD's tree {head} passed in {records / 'ci.log'}\n"
    )
    monkeypatch.setattr(sys, "argv", ["sweep_evidence", "HEAD", "no-such-revision"])
    assert main() == UNREADABLE
    monkeypatch.setattr(sys, "argv", ["sweep_evidence", "HEAD~1", "HEAD"])
    assert main() == MISSING


def test_the_command_reads_the_records_where_the_variable_points(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """With ``ALETHEIA_CI_OUTPUT`` set, a log beside the checkout vouches for nothing."""
    head = LogLine("1" * 40)
    _log(
        records_dir(_command_in(tmp_path, monkeypatch), {}), LogName("ci.log"), head, head, _PASSED
    )
    monkeypatch.setenv(_RECORDS_ENV, str(tmp_path / "elsewhere"))
    monkeypatch.setattr(sys, "argv", ["sweep_evidence", "HEAD"])
    assert main() == MISSING
    _log(tmp_path / "elsewhere", LogName("ci.log"), head, head, _PASSED)
    assert main() == FOUND


def test_the_command_refuses_a_relative_records_directory(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """A relative ``ALETHEIA_CI_OUTPUT`` exits 2 naming it, before any tree is asked for."""
    _ = _command_in(tmp_path, monkeypatch)
    monkeypatch.setenv(_RECORDS_ENV, EnvValue("records"))
    monkeypatch.setattr(sys, "argv", ["sweep_evidence", "HEAD"])
    assert main() == UNREADABLE
    assert capsys.readouterr().out.startswith("sweep-evidence: ALETHEIA_CI_OUTPUT names 'records'")


def test_the_command_outside_a_checkout_exits_2_saying_so(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """Where git names no checkout the command exits 2 with the reason ``git_toplevel`` gives."""

    def no_checkout(start: Path | None = None) -> Path:
        message = f"not inside a git work tree: {start}"
        raise RuntimeError(message)

    monkeypatch.setattr("tools.sweep_evidence.git_toplevel", no_checkout)
    monkeypatch.setattr(sys, "argv", ["sweep_evidence", "HEAD"])
    assert main() == UNREADABLE
    assert capsys.readouterr().out.startswith("sweep-evidence: not inside a git work tree: ")
