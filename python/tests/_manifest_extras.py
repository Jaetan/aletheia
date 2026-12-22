# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The requirements each extra of the Python binding asks, read from its manifest."""

from __future__ import annotations

import tomllib
from typing import TypedDict, cast

from _repo_root import REPO_ROOT

from tools._manifests import (
    DistributionName,
    ExtraName,
    ManifestText,
    VersionSpec,
    normalized,
    requirement,
)

_Project = TypedDict("_Project", {"optional-dependencies": dict[ExtraName, list[ManifestText]]})


class _Manifest(TypedDict):
    """The one table of ``python/pyproject.toml`` this file reads."""

    project: _Project


def asked_by(extra: ExtraName) -> dict[DistributionName, VersionSpec]:
    """Return the range of each distribution ``extra`` asks, by its normalised name."""
    text = (REPO_ROOT / "python" / "pyproject.toml").read_text(encoding="utf-8")
    manifest = cast("_Manifest", tomllib.loads(text))
    entries = manifest["project"]["optional-dependencies"][extra]
    return {
        normalized(read.name): read.spec
        for entry in entries
        if (read := requirement(entry)) is not None
    }
