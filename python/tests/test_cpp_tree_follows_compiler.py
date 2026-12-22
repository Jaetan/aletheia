# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""A C++ build tree compiles its files again once its compiler or its library is another one.

A compiler or a standard library upgraded in place moves no date a build reads,
so a tree could keep the objects made with the last one and pass every C++ gate
without the new one.  The tests configure ``cpp/CMakeLists.txt`` itself, as far
as the libraries it fetches, through a compiler whose version line they write,
and whose standard library's macros they write too.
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
# The macros a compiler prints for the standard library's ``<version>`` header.
MacroText = NewType("MacroText", str)
# How often the tree's one file has been compiled.
CompileCount = NewType("CompileCount", int)

_OLD = VersionText("Some clang version 23.1.5 (2)\nInstalledDir: /one\n")
_NEW = VersionText("Some clang version 23.1.8 (1)\nInstalledDir: /one\n")
_OLD_ELSEWHERE = VersionText("Some clang version 23.1.5 (2)\nInstalledDir: /two\n")

_LIBRARY = MacroText("#define _GLIBCXX_RELEASE 16\n#define __GLIBCXX__ 20261120\n")
_NEW_LIBRARY = MacroText("#define _GLIBCXX_RELEASE 16\n#define __GLIBCXX__ 20261205\n")
_LIBRARY_AND_MORE = MacroText(f"#define __cpp_lib_ranges 202302L\n{_LIBRARY}")
_OTHER_LIBRARY = MacroText("#define _LIBCPP_VERSION 230105\n")
_NEW_OTHER_LIBRARY = MacroText("#define _LIBCPP_VERSION 230108\n")
# A configured flag, and what the compiler prints for the library it chooses.
_CHOICE = CommandWord("-DTHE_OTHER_LIBRARY")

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
# Clang under the version text and the library's macros the test wrote, noting each
# compile of the one file.
_COMPILER = """\
#!/bin/sh
if [ "$1" = --version ]; then exec cat "@SCRATCH@/version"; fi
case "$*" in
    *-DTHE_OTHER_LIBRARY*"-include version"*) exec cat "@SCRATCH@/chosen" ;;
    *"-include version"*) exec cat "@SCRATCH@/library" ;;
    *unit.cpp*) echo compiled >> "@SCRATCH@/compiles" ;;
esac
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

    def configured(self, *flags: CommandWord) -> _Answer:
        """Configure the tree with those compile flags, or configure it again."""
        return self._cmake(
            CommandWord("-S"),
            CommandWord(str(REPO_ROOT / "cpp")),
            CommandWord("-B"),
            CommandWord(str(self.scratch / "tree")),
            CommandWord(f"-DCMAKE_CXX_COMPILER={self.scratch / 'compiler'}"),
            CommandWord(f"-DCMAKE_PROJECT_aletheia-cpp_INCLUDE={self.scratch / 'first.cmake'}"),
            CommandWord(f"-DCMAKE_CXX_FLAGS={' '.join(flags)}"),
        )

    def compiles_under(
        self,
        version: VersionText,
        library: MacroText = _LIBRARY,
        flags: tuple[CommandWord, ...] = (),
    ) -> CompileCount:
        """Configure and build under that compiler and library, and count every compile so far."""
        _ = (self.scratch / "version").write_text(version, encoding="ascii")
        _ = (self.scratch / "library").write_text(library, encoding="ascii")
        configured = self.configured(*flags)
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


@pytest.mark.parametrize(
    ("old", "new"),
    [
        pytest.param(_LIBRARY, _NEW_LIBRARY, id="libstdcxx"),
        pytest.param(_OTHER_LIBRARY, _NEW_OTHER_LIBRARY, id="libcxx"),
    ],
)
def test_a_file_is_compiled_again_under_another_library(
    tmp_path: Path, old: MacroText, new: MacroText
) -> None:
    """An upgrade of the standard library alone compiles the files again."""
    tree = _tree(tmp_path)
    assert [tree.compiles_under(_OLD, library) for library in (old, new)] == [1, 2]


def test_a_file_is_kept_under_the_same_library(tmp_path: Path) -> None:
    """The library's own version decides alone, whatever other macros it defines."""
    tree = _tree(tmp_path)
    counts = [tree.compiles_under(_OLD, library) for library in (_LIBRARY, _LIBRARY_AND_MORE)]
    assert counts == [1, 1]


def test_the_library_is_the_one_the_configured_flags_choose(tmp_path: Path) -> None:
    """A flag can choose another library, whose upgrade compiles the files again."""
    tree = _tree(tmp_path)
    counts: list[CompileCount] = []
    for chosen in (_OTHER_LIBRARY, _NEW_OTHER_LIBRARY):
        _ = (tmp_path / "chosen").write_text(chosen, encoding="ascii")
        counts.append(tree.compiles_under(_OLD, flags=(_CHOICE,)))
    assert counts == [1, 2]


def test_the_versions_reach_the_compiler_as_plain_words(tmp_path: Path) -> None:
    """The mutation plugin splits the recorded command line, so a space would cut a flag."""
    _ = _tree(tmp_path).compiles_under(_OLD)
    database = (tmp_path / "tree" / "compile_commands.json").read_text(encoding="utf-8")
    assert " -DALETHEIA_COMPILER=Some_clang_version_23_1_5__2_ " in database
    assert " -DALETHEIA_LIBRARY=20261120 " in database


def test_a_compiler_that_tells_no_version_stops_the_configure(tmp_path: Path) -> None:
    """A tree that cannot read its compiler's version would not see the next upgrade."""
    refused = _tree(tmp_path).configured()
    assert refused.status == 1
    assert "execute_process failed" in refused.errors


def test_a_library_that_tells_no_version_stops_the_configure(tmp_path: Path) -> None:
    """A tree that cannot read its library's version would not see the next upgrade."""
    tree = _tree(tmp_path)
    _ = (tmp_path / "version").write_text(_OLD, encoding="ascii")
    _ = (tmp_path / "library").write_text("#define _GLIBCXX_RELEASE 16\n", encoding="ascii")
    refused = tree.configured()
    assert refused.status == 1
    assert "  The C++ standard library tells no version of its own.\n" in refused.errors
