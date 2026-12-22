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

from _manifest_extras import asked_by

from tools._manifests import DistributionName, ExtraName, VersionSpec

_LINT_TOOLS = tuple(
    DistributionName(name) for name in ("astroid", "basedpyright", "pylint", "ruff")
)
# One release and nothing else: a ``==4.*`` admits every release of its line.
_ONE_RELEASE = re.compile(r"==\d+(?:\.\d+)*")


def test_each_lint_tool_is_pinned_to_one_release() -> None:
    """A lint tool the dev extra leaves out, or admits more than one release of, is named."""
    specs = asked_by(ExtraName("dev"))
    asked = {tool: specs.get(tool, VersionSpec("absent")) for tool in _LINT_TOOLS}
    assert {tool: spec for tool, spec in asked.items() if not _ONE_RELEASE.fullmatch(spec)} == {}
