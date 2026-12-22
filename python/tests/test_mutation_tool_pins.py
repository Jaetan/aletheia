# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Every place that installs gremlins or cargo-mutants names the release the record pins.

``docs/MUTATION_BENCH.yaml`` records each lane's figures, which are counts one
release of the lane's tool gives, so it names that release and the runner
refuses any other.  An install line that names another release, or none, sends
its reader to a tool the lane refuses.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import TYPE_CHECKING, Final, NamedTuple, NewType

import pytest
from _gremlins import install_gremlins

from tools import mutation_go, mutation_rust
from tools._common import RelPath, git_ls_files
from tools.mutation_go import check_gremlins, pinned_gremlins
from tools.mutation_report import ToolVersion
from tools.mutation_rust import check_cargo_mutants, pinned_version

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Callable

    from tools.mutation_report import Spec

_REPO: Final = Path(__file__).resolve().parents[2]

# A tool as its command names it.
_Tool = NewType("_Tool", str)


class _Command(NamedTuple):
    """How a line installs a tool, and the release it names there, if any."""

    tool: _Tool
    pattern: re.Pattern[Prose]


_RELEASE = r"(?P<release>[^\s`'\"]+)"
_COMMANDS: Final = (
    _Command(_Tool("gremlins"), re.compile(rf"go install \S+/cmd/gremlins(?:@v?{_RELEASE})?")),
    _Command(
        _Tool("cargo-mutants"),
        re.compile(rf"cargo install cargo-mutants(?: --version {_RELEASE})?"),
    ),
)

# What a document writes for the release where it sends the reader to the record.
_THE_PIN: Final = "<pin>"


class _Install(NamedTuple):
    """A line that installs a tool, and the release it names, or None where it names none."""

    tool: _Tool
    release: ToolVersion | None
    line: Prose


def _installs(text: Prose) -> list[_Install]:
    """Find every install of either tool in a text."""
    return [
        _Install(tool, None if release is None else ToolVersion(release), Prose(line.strip()))
        for line in text.splitlines()
        for tool, pattern in _COMMANDS
        for release in (match["release"] for match in pattern.finditer(line))
    ]


def _pins() -> dict[_Tool, ToolVersion]:
    """Read the release the record pins of each tool."""
    gremlins, cargo_mutants = pinned_gremlins(), pinned_version()
    assert gremlins is not None
    assert cargo_mutants is not None
    return {
        _Tool("gremlins"): ToolVersion(gremlins),
        _Tool("cargo-mutants"): ToolVersion(cargo_mutants),
    }


def _off_the_pin(installs: list[_Install]) -> list[_Install]:
    """Keep the installs that name neither the recorded release nor the record itself."""
    pins = _pins()
    return [
        install for install in installs if install.release not in {pins[install.tool], _THE_PIN}
    ]


@pytest.mark.process("which files the real tree tracks is git's own answer")
def test_every_install_in_the_tree_names_the_recorded_release() -> None:
    """The workflow, the record and the guides send a reader to the release the runner takes.

    A Python file installs nothing: the runner's messages are read as it prints
    them, below.
    """
    texts = {
        path: Prose((_REPO / path).read_text(encoding="utf-8", errors="replace"))
        for path in git_ls_files(_REPO, RelPath("."))
        if not path.endswith(".py")
    }
    found = {path: installs for path, text in texts.items() if (installs := _installs(text))}
    assert {path: off for path, installs in found.items() if (off := _off_the_pin(installs))} == {}
    for tool, _ in _COMMANDS:
        places = {path for path, installs in found.items() if tool in {i.tool for i in installs}}
        assert {".github/workflows/pr-heavy-lanes.yml", "docs/MUTATION_BENCH.yaml"} <= places, tool


_GREMLINS: Final = "go install github.com/go-gremlins/gremlins/cmd/gremlins"
_CARGO_MUTANTS: Final = "cargo install cargo-mutants"


@pytest.mark.parametrize(
    "line",
    [
        Prose(_GREMLINS),
        Prose(f"{_GREMLINS}@latest"),
        Prose(f"{_GREMLINS}@v0.0.1"),
        Prose(f"(`{_GREMLINS}@v0.0.1`, which lands in ~/go/bin)"),
        Prose(f"{_CARGO_MUTANTS} --locked"),
        Prose(f"run: {_CARGO_MUTANTS} --version 0.0.1 --locked"),
    ],
)
def test_an_install_of_no_release_or_another_is_found(line: Prose) -> None:
    """The scan names a line without a release, with a floating one and with another one."""
    [install] = _off_the_pin(_installs(line))
    assert install.line == line


def test_an_install_of_the_recorded_release_passes() -> None:
    """The release itself passes, in a command or quoted in prose, and so does its placeholder."""
    pins = _pins()
    lines = [
        f"{_GREMLINS}@v{pins[_Tool('gremlins')]}",
        f"(`{_GREMLINS}@v{_THE_PIN}`, which lands in ~/go/bin)",
        f"run: {_CARGO_MUTANTS} --version {pins[_Tool('cargo-mutants')]} --locked",
        f"`{_CARGO_MUTANTS} --version {_THE_PIN} --locked`",
    ]
    installs = _installs(Prose("\n".join(lines)))
    assert [install.line for install in installs] == lines
    assert not _off_the_pin(installs)


def test_the_runner_s_messages_install_the_recorded_release(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """What the runner prints where a tool is not there installs the release it would take."""
    _ = install_gremlins(monkeypatch, missing="gremlins")
    said = check_gremlins(pinned_gremlins())
    assert isinstance(said, str)
    assert [install.tool for install in _installs(said)] == ["gremlins"]
    assert not _off_the_pin(_installs(said))


def _nothing_recorded() -> Spec:
    """Stand in for a record that holds nothing."""
    return {}


def _no_release_recorded() -> Spec:
    """Stand in for a record whose blocks name no release."""
    return {"bindings": {"go": {"tool": "gremlins"}, "rust": {"tool": "cargo-mutants"}}}


@pytest.mark.parametrize("record", [_nothing_recorded, _no_release_recorded])
def test_a_record_that_pins_no_release_is_refused(
    monkeypatch: pytest.MonkeyPatch, record: Callable[[], Spec]
) -> None:
    """With no release to hold a tool to, each lane says so and does not run what is there."""
    monkeypatch.setattr(mutation_go, "load_spec", record)
    monkeypatch.setattr(mutation_rust, "load_spec", record)
    assert check_gremlins(pinned_gremlins()) == (
        "docs/MUTATION_BENCH.yaml pins no gremlins release"
    )
    assert check_cargo_mutants(pinned_version()) == (
        "docs/MUTATION_BENCH.yaml pins no cargo-mutants release"
    )
