# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The toolchain pins the building guide's prerequisites state are the tree's own.

Four pins are held, each where the guide spells it, its fences included, to
the file that pins it:

* the standard-library tag ``git checkout v<tag>`` checks out, to the
  ``STDLIB_VERSION`` the full-CI workflow clones (``aletheia.agda-lib``
  depends on the library's name, which a point release keeps);
* the ``cmake version <floor>`` a check prints, to the ``VERSION`` of
  ``cpp/CMakeLists.txt``'s ``cmake_minimum_required``;
* the ``go version go<floor>`` a check prints, to the major and minor version
  of ``go/go.mod``'s ``go`` directive;
* the ``requires-python = ">=<floor>"`` the guide quotes, to the one
  ``python/pyproject.toml`` states.

Every stated value that differs from its file's is a finding, as is a pin the
guide no longer states, and a file untracked, unread or no longer pinning,
since each leaves the stated pin with nothing to hold.

The Go binding has one floor, ``go/go.mod``'s: the ``Requires Go <floor>+`` the
distribution guide states is held to its major and minor version the same way,
and the ``go`` directive of every other tracked ``go.mod`` and ``go.work`` to
its whole version, so a module or the workspace declaring another version, or
none, is a finding naming the file.  These come after the four pins, the
distribution guide first, then the files in path order, and are left out when
``go/go.mod`` itself gives no version, which the Go pin already reports.

The toolchain support policy states the release every build uses beside the
file that pins it, and each is held the same way: the Go release
``.go-version`` names, the Rust channel ``rust-toolchain.toml`` names, read as
TOML, the LLVM upstream ``cpp/toolchain/check_upstream.sh`` records, and the
``libstdc++ <release>`` the C++ binding is built against, to the package the
full-CI workflow's toolchain install names.  Their findings come last, in that
order.
"""

from __future__ import annotations

import re
from pathlib import PurePosixPath
from typing import TYPE_CHECKING, NewType

from tools._common import RelPath
from tools._toolchain_pins import (
    GO_PIN_FILE,
    RUST_PIN_FILE,
    UPSTREAM_CHECK_FILE,
    go_release,
    llvm_upstream,
    rust_channel,
)
from tools.docs_arms import BUILDING_GUIDE, Unread, missing, read_tracked

from aletheia.common_types import PositiveInt, Prose

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence
    from pathlib import Path

# A version as a pin spells it, digits with dots between.
Version = NewType("Version", str)

FULL_CI_WORKFLOW = RelPath(".github/workflows/pr-full-ci.yml")
CMAKE = RelPath("cpp/CMakeLists.txt")
GO_MOD = RelPath("go/go.mod")
PYPROJECT = RelPath("python/pyproject.toml")
DISTRIBUTION_GUIDE = RelPath("docs/development/DISTRIBUTION.md")
# The files whose ``go`` directive Go reads: a module's and a workspace's.
GO_DIRECTIVE_FILES = frozenset({"go.mod", "go.work"})

_STDLIB_STATED = re.compile(r"git checkout v(\d+(?:\.\d+)*)")
_STDLIB_PINNED = re.compile(r"STDLIB_VERSION: 'v(\d+(?:\.\d+)*)'")
_CMAKE_STATED = re.compile(r"cmake version (\d+(?:\.\d+)*)")
_CMAKE_PINNED = re.compile(r"cmake_minimum_required\(VERSION (\d+(?:\.\d+)*)")
_GO_STATED = re.compile(r"go version go(\d+\.\d+)")
_GO_PINNED = re.compile(r"^go (\d+\.\d+)", re.MULTILINE)
_GO_REQUIRED = re.compile(r"Requires Go (\d+\.\d+)\+")
# A ``go`` directive's whole version, as the file spells it.
_GO_DIRECTIVE = re.compile(r"^go[ \t]+(\S+)", re.MULTILINE)
_PYTHON = re.compile(r'requires-python = ">=(\d+(?:\.\d+)*)"')

# The toolchain support policy spells each release in parentheses after the file pinning it.
_GO_TOOLCHAIN_STATED = re.compile(r"`\.go-version` names \((\d+(?:\.\d+)*)\)")
_RUST_TOOLCHAIN_STATED = re.compile(r"`rust-toolchain\.toml` names \((\d+(?:\.\d+)*)\)")
_LLVM_UPSTREAM_STATED = re.compile(
    r"`cpp/toolchain/check_upstream\.sh` records \((\d+(?:\.\d+)*)\)"
)
_LIBSTDCXX_STATED = re.compile(r"libstdc\+\+ (\d+)")
# The library's package on the toolchain install's own line, as a comment may name it too.
_LIBSTDCXX_PINNED = re.compile(r"cpp/toolchain/install\.sh .*\blibstdc\+\+-(\d+)-dev\b")


def _numbers(version: Version) -> tuple[PositiveInt, ...]:
    """Return ``version``'s numbers, so versions compare as numbers rather than as text."""
    return tuple(int(part) for part in version.split("."))


def _held(
    name: Prose,
    stated: set[Version],
    source: RelPath,
    pinned: Version | None,
    guide: RelPath = BUILDING_GUIDE,
) -> list[Prose]:
    """Return the findings of one pin: each value ``guide`` states differing from ``pinned``."""
    if pinned is None:
        return [Prose(f"{source}: pins no {name} version, so the guide's is unchecked")]
    if not stated:
        return [Prose(f"{guide}: no longer states the {name} pin {source} holds")]
    return [
        Prose(f"{guide}: states the {name} pin {value}, where {source} pins {pinned}")
        for value in sorted(stated - {pinned}, key=_numbers)
    ]


def _libstdcxx_release(text: Prose) -> Version | None:
    """Return the libstdc++ release a workflow's toolchain install names, or None."""
    found = _LIBSTDCXX_PINNED.search(text)
    return None if found is None else Version(found[1])


def _pin_text(
    root: Path, tracked: Sequence[RelPath], name: Prose, source: RelPath
) -> Prose | Unread:
    """Return ``source``'s text, or the finding saying the guide's ``name`` pin is unchecked."""
    unchecked = Prose(f"the {name} pin the guide states is unchecked")
    if source not in tracked:
        return Unread(missing(source, tracked, unchecked))
    return read_tracked(root, source, unchecked)


def _one_go_floor(
    root: Path,
    tracked: Sequence[RelPath],
    documents: Mapping[RelPath, Prose],
    go_mod: Prose,
) -> list[Prose]:
    """Hold the distribution guide's Go floor and every other ``go`` directive to ``go_mod``'s."""
    floor = _GO_PINNED.search(go_mod)
    whole = _GO_DIRECTIVE.search(go_mod)
    if floor is None or whole is None:
        return []
    out: list[Prose] = []
    if DISTRIBUTION_GUIDE in documents:
        distribution = documents[DISTRIBUTION_GUIDE]
        stated = {Version(match[1]) for match in _GO_REQUIRED.finditer(distribution)}
        out.extend(_held(Prose("Go"), stated, GO_MOD, Version(floor[1]), DISTRIBUTION_GUIDE))
    else:
        out.append(missing(DISTRIBUTION_GUIDE, tracked, Prose("the Go pin it states is unchecked")))
    for rel in sorted(tracked):
        if rel == GO_MOD or PurePosixPath(rel).name not in GO_DIRECTIVE_FILES:
            continue
        text = read_tracked(root, rel, Prose("its go directive is unchecked"))
        if isinstance(text, Unread):
            out.append(text.finding)
            continue
        found = _GO_DIRECTIVE.search(text)
        if found is None:
            out.append(Prose(f"{rel}: declares no go version, where {GO_MOD} declares {whole[1]}"))
        elif found[1] != whole[1]:
            out.append(Prose(f"{rel}: declares go {found[1]}, where {GO_MOD} declares {whole[1]}"))
    return out


def findings(
    root: Path, tracked: Sequence[RelPath], documents: Mapping[RelPath, Prose]
) -> list[Prose]:
    """Return one finding per pin the guide states that its file does not hold.

    Args:
        root: The repository root.
        tracked: Every tracked path, as ``git ls-files`` prints it.
        documents: Each tracked Markdown file's text the work tree gives, by repo-relative path.

    Returns:
        The findings of the standard library, CMake, Go and Python pins in that
        order, each pin's differing values in version order; for a pin, its
        file untracked or unread instead; alone, the guide untracked or unread.
        Then the findings of the Go binding's one floor: the distribution
        guide's, then each other ``go.mod`` and ``go.work`` in path order.

        Last, the findings of the toolchain support policy's Go, Rust, LLVM and
        libstdc++ pins, in that order.

    """
    if BUILDING_GUIDE not in documents:
        return [missing(BUILDING_GUIDE, tracked, Prose("the pins it states are unchecked"))]
    guide = documents[BUILDING_GUIDE]
    out: list[Prose] = []
    go_mod: Prose | None = None
    for name, stated, source, pinned in (
        (Prose("standard-library"), _STDLIB_STATED, FULL_CI_WORKFLOW, _STDLIB_PINNED),
        (Prose("CMake"), _CMAKE_STATED, CMAKE, _CMAKE_PINNED),
        (Prose("Go"), _GO_STATED, GO_MOD, _GO_PINNED),
        (Prose("Python"), _PYTHON, PYPROJECT, _PYTHON),
    ):
        text = _pin_text(root, tracked, name, source)
        if isinstance(text, Unread):
            out.append(text.finding)
            continue
        if source == GO_MOD:
            go_mod = text
        found = pinned.search(text)
        values = {Version(match[1]) for match in stated.finditer(guide)}
        out.extend(_held(name, values, source, Version(found[1]) if found else None))
    if go_mod is not None:
        out.extend(_one_go_floor(root, tracked, documents, go_mod))
    for name, stated, source, read in (
        (Prose("Go toolchain"), _GO_TOOLCHAIN_STATED, GO_PIN_FILE, go_release),
        (Prose("Rust toolchain"), _RUST_TOOLCHAIN_STATED, RUST_PIN_FILE, rust_channel),
        (Prose("LLVM upstream"), _LLVM_UPSTREAM_STATED, UPSTREAM_CHECK_FILE, llvm_upstream),
        (Prose("libstdc++"), _LIBSTDCXX_STATED, FULL_CI_WORKFLOW, _libstdcxx_release),
    ):
        text = _pin_text(root, tracked, name, source)
        if isinstance(text, Unread):
            out.append(text.finding)
            continue
        values = {Version(match[1]) for match in stated.finditer(guide)}
        pinned = read(text)
        out.extend(_held(name, values, source, None if pinned is None else Version(pinned)))
    return out
