# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""A C++ build tree compiles its files again once its compiler is another one.

A compiler upgraded in place moves no date a build reads, so a tree could keep
the objects of the last one and pass every C++ gate without the new one.  The
tests configure ``cpp/CMakeLists.txt`` itself, as far as the libraries it
fetches, through a compiler whose version line they write.
"""

from __future__ import annotations

import os
import subprocess
from typing import TYPE_CHECKING, NamedTuple, NewType

import pytest
from _processes import CommandWord
from _repo_root import REPO_ROOT

from aletheia.common_types import ExitStatus, Prose

if TYPE_CHECKING:
    from pathlib import Path

pytestmark = pytest.mark.process("which files cmake and make compile again is their own answer")

# What a compiler prints for ``--version``: a line that names its release, then others.
VersionText = NewType("VersionText", str)
# How often the tree's one file has been compiled.
CompileCount = NewType("CompileCount", int)

_OLD = VersionText("Some clang version 23.1.5 (2)\nInstalledDir: /one\n")
_NEW = VersionText("Some clang version 23.1.8 (1)\nInstalledDir: /one\n")
_OLD_ELSEWHERE = VersionText("Some clang version 23.1.5 (2)\nInstalledDir: /two\n")

# Ends the configure where the build file turns to the libraries it fetches, with
# one file to compile in their place, so that no test reads the network.
_FIRST_FETCHED = """\
macro(include name)
    if("${name}" STREQUAL "FetchContent")
        add_library(first_fetched OBJECT "@SCRATCH@/unit.cpp")
        return()
    endif()
    _include("${name}" ${ARGN})
endmacro()
"""
# Clang under the version text the test wrote, noting each compile of the one file.
_COMPILER = """\
#!/bin/sh
if [ "$1" = --version ]; then exec cat "@SCRATCH@/version"; fi
case "$*" in *unit.cpp*) echo compiled >> "@SCRATCH@/compiles" ;; esac
exec clang++-23 "$@"
"""


class _Answer(NamedTuple):
    """What a run of cmake answered: its exit status and what it wrote to stderr."""

    status: ExitStatus
    errors: Prose


class _Tree(NamedTuple):
    """A build tree of ``cpp/CMakeLists.txt``, beside the files its compiler reads and writes."""

    scratch: Path

    def _cmake(self, *words: CommandWord) -> _Answer:
        # A cache would answer a compile in the compiler's place.
        environment = {**os.environ, "CCACHE_DISABLE": "1"}
        command = [CommandWord("cmake"), *words]
        done = subprocess.run(command, env=environment, capture_output=True, text=True, check=False)
        return _Answer(ExitStatus(done.returncode), Prose(done.stderr))

    def configured(self) -> _Answer:
        """Configure the tree, or configure it again."""
        return self._cmake(
            CommandWord("-S"),
            CommandWord(str(REPO_ROOT / "cpp")),
            CommandWord("-B"),
            CommandWord(str(self.scratch / "tree")),
            CommandWord(f"-DCMAKE_CXX_COMPILER={self.scratch / 'compiler'}"),
            CommandWord(f"-DCMAKE_PROJECT_aletheia-cpp_INCLUDE={self.scratch / 'first.cmake'}"),
        )

    def compiles_under(self, version: VersionText) -> CompileCount:
        """Configure and build under a compiler of that version, and count every compile so far."""
        _ = (self.scratch / "version").write_text(version, encoding="ascii")
        configured = self.configured()
        assert configured.status == 0, configured.errors
        built = self._cmake(CommandWord("--build"), CommandWord(str(self.scratch / "tree")))
        assert built.status == 0, built.errors
        return CompileCount(len((self.scratch / "compiles").read_bytes().splitlines()))


def _tree(scratch: Path) -> _Tree:
    """Write the one file, the compiler and the stand-in for the fetched libraries."""
    _ = (scratch / "unit.cpp").write_text("int unit() { return 0; }\n", encoding="ascii")
    for name, text in (("first.cmake", _FIRST_FETCHED), ("compiler", _COMPILER)):
        _ = (scratch / name).write_text(text.replace("@SCRATCH@", str(scratch)), encoding="ascii")
    (scratch / "compiler").chmod(0o755)
    return _Tree(scratch)


def test_a_file_is_compiled_again_under_another_compiler(tmp_path: Path) -> None:
    """An upgrade compiles the fetched libraries' files again, and so every file after them."""
    tree = _tree(tmp_path)
    assert [tree.compiles_under(version) for version in (_OLD, _NEW)] == [1, 2]


def test_a_file_is_kept_under_the_same_compiler(tmp_path: Path) -> None:
    """The line that names the release decides alone, so a tree stays incremental."""
    tree = _tree(tmp_path)
    assert [tree.compiles_under(version) for version in (_OLD, _OLD, _OLD_ELSEWHERE)] == [1, 1, 1]


def test_the_version_reaches_the_compiler_as_one_plain_word(tmp_path: Path) -> None:
    """The mutation plugin splits the recorded command line, so a space would cut the flag."""
    _ = _tree(tmp_path).compiles_under(_OLD)
    database = (tmp_path / "tree" / "compile_commands.json").read_text(encoding="utf-8")
    assert " -DALETHEIA_COMPILER=Some_clang_version_23_1_5__2_ " in database


def test_a_compiler_that_tells_no_version_stops_the_configure(tmp_path: Path) -> None:
    """A tree that cannot read its compiler's version would not see the next upgrade."""
    refused = _tree(tmp_path).configured()
    assert refused.status == 1
    assert "execute_process failed" in refused.errors
