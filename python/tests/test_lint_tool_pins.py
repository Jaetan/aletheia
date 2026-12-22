# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The tools of the lint gates are pinned to one release each in the dev extra.

A lint tool's findings are the gate, so a venv and CI answer alike only when
they hold one release: a range admits each new one on CI, where the venv is
fresh, and leaves a local venv on the last it installed.  astroid is pinned
beside pylint, whose findings follow its parser's release as much as its own.
"""

from __future__ import annotations

import re
import tomllib
from typing import TypedDict, cast

from _repo_root import REPO_ROOT

from tools._manifests import DistributionName, ManifestText, VersionSpec, normalized, requirement

_LINT_TOOLS = tuple(
    DistributionName(name) for name in ("astroid", "basedpyright", "pylint", "ruff")
)
# One release and nothing else: a ``==4.*`` admits every release of its line.
_ONE_RELEASE = re.compile(r"==\d+(?:\.\d+)*")


class _Extras(TypedDict):
    """The extras this file reads, each a list of requirements."""

    dev: list[ManifestText]


_Project = TypedDict("_Project", {"optional-dependencies": _Extras})


class _Manifest(TypedDict):
    """The one table of ``python/pyproject.toml`` this file reads."""

    project: _Project


def test_each_lint_tool_is_pinned_to_one_release() -> None:
    """A lint tool the dev extra leaves out, or admits more than one release of, is named."""
    text = (REPO_ROOT / "python" / "pyproject.toml").read_text(encoding="utf-8")
    manifest = cast("_Manifest", tomllib.loads(text))
    entries = manifest["project"]["optional-dependencies"]["dev"]
    specs = {
        normalized(read.name): read.spec
        for entry in entries
        if (read := requirement(entry)) is not None
    }
    asked = {tool: specs.get(tool, VersionSpec("absent")) for tool in _LINT_TOOLS}
    assert {tool: spec for tool, spec in asked.items() if not _ONE_RELEASE.fullmatch(spec)} == {}
