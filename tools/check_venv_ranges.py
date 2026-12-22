# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Hold what this venv installs to the ranges ``python/pyproject.toml`` asks.

A venv keeps what its last install resolved, while CI installs a fresh venv on
every run, the newest release each range admits.  A range moved past what a
local venv holds therefore gives the local gates a tool CI no longer runs.

The gate reads the requirements the project's dependencies and the extras CI's
venvs install name, ``dev`` and ``mutation`` (``INSTALLED_EXTRAS``), following
a requirement on the project itself to the extras it names, as pip does.  It
holds the version the interpreter running it has installed of each to its
range: a distribution outside its range, or not installed, is a finding, with
the ``pip install`` that brings each in.

Exit 0 when every requirement is met, 1 on a finding, 2 when
``python/pyproject.toml``, one of those extras or one of its requirements
cannot be read.
"""

from __future__ import annotations

import argparse
import importlib.metadata
import shlex
import sys
import tomllib
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType, TypedDict, cast

from packaging.specifiers import SpecifierSet

from tools._common import CommandWord, RelPath, emit
from tools._manifests import (
    DistributionName,
    ExtraName,
    ManifestText,
    Requirement,
    normalized,
    own_extras,
    requirement,
)
from tools._progress import reporting

from aletheia.common_types import ExitStatus, Prose

if TYPE_CHECKING:
    from collections.abc import Callable, Sequence

# A version a distribution's installed metadata records.
InstalledVersion = NewType("InstalledVersion", str)

REPO_ROOT = Path(__file__).resolve().parent.parent
PYPROJECT = RelPath("python/pyproject.toml")
# The extras the workflows' venvs install: ``dev`` in every one, ``mutation``
# beside it in the full and heavy lanes.
INSTALLED_EXTRAS = (ExtraName("dev"), ExtraName("mutation"))
# Where a finding says the project's own dependencies are listed.
_DEPENDENCIES = Prose("its dependencies")

_Project = TypedDict(
    "_Project",
    {
        "name": DistributionName,
        "dependencies": list[ManifestText],
        "optional-dependencies": dict[ExtraName, list[ManifestText]],
    },
    total=False,
)


class _PyManifest(TypedDict, total=False):
    project: _Project


class _Listed(NamedTuple):
    """A list of requirements the manifest declares, and where a finding says it is."""

    where: Prose
    entries: list[ManifestText]


class Asked(NamedTuple):
    """A requirement the venv must meet, and the list of the manifest that names it."""

    where: Prose
    wanted: Requirement


class UnreadManifestError(Exception):
    """An extra the gate reads, or one of the requirements it lists, cannot be read."""


def asked(text: Prose) -> list[Asked]:
    """Return what the manifest ``text`` asks: its dependencies, then the installed extras.

    Each extra is read once, the installed extras first and then those a
    requirement on the project itself names; that requirement is followed, not
    returned.  Raises ``tomllib.TOMLDecodeError`` when ``text`` is no TOML, and
    ``UnreadManifestError`` when an extra or a requirement cannot be read.
    """
    project = cast("_PyManifest", tomllib.loads(text)).get("project", {})
    name = project.get("name", DistributionName(""))
    defined = project.get("optional-dependencies", {})
    dependencies = project.get("dependencies", [])
    lists = [_Listed(_DEPENDENCIES, dependencies)]
    pending = [*INSTALLED_EXTRAS, *own_extras(name, dependencies)]
    read: set[ExtraName] = set()
    while pending:
        extra = pending.pop(0)
        if extra in read:
            continue
        read.add(extra)
        if extra not in defined:
            message = f"{PYPROJECT} declares no [{extra}] extra"
            raise UnreadManifestError(message)
        lists.append(_Listed(Prose(f"[{extra}]"), defined[extra]))
        pending.extend(own_extras(name, defined[extra]))
    out: list[Asked] = []
    for where, entries in lists:
        for entry in entries:
            wanted = requirement(entry)
            if wanted is None:
                message = f"{PYPROJECT}: cannot read the requirement {entry!r} in {where}"
                raise UnreadManifestError(message)
            if normalized(wanted.name) != normalized(name):
                out.append(Asked(where, wanted))
    return out


def unmet(
    wanted: Sequence[Asked], installed: Callable[[DistributionName], InstalledVersion | None]
) -> list[Asked]:
    """Return each requirement whose distribution ``installed`` finds out of range or absent."""
    out: list[Asked] = []
    for one in wanted:
        have = installed(one.wanted.name)
        if have is None or not SpecifierSet(one.wanted.spec).contains(have):
            out.append(one)
    return out


def installed_version(name: DistributionName) -> InstalledVersion | None:
    """Return the version of ``name`` installed beside this interpreter, or None if absent."""
    try:
        return InstalledVersion(importlib.metadata.version(name))
    except importlib.metadata.PackageNotFoundError:
        return None


def main(argv: list[CommandWord] | None = None) -> ExitStatus:
    """Hold each installed distribution to its range; print what differs; return the exit code."""
    _ = argparse.ArgumentParser(description=__doc__).parse_args(argv)
    try:
        wanted = asked(Prose((REPO_ROOT / PYPROJECT).read_text(encoding="utf-8")))
    except (OSError, tomllib.TOMLDecodeError) as error:
        emit(f"check-venv-ranges: {PYPROJECT}: {error}")
        return ExitStatus(2)
    except UnreadManifestError as error:
        emit(f"check-venv-ranges: {error}")
        return ExitStatus(2)
    refused = unmet(wanted, installed_version)
    for where, one in refused:
        have = installed_version(one.name)
        state = "it is not installed" if have is None else f"{have} is installed"
        emit(f"check-venv-ranges: {PYPROJECT} asks {one.name}{one.spec} in {where}, and {state}")
    if refused:
        specs = " ".join(shlex.quote(f"{one.name}{one.spec}") for _, one in refused)
        emit(f"check-venv-ranges: run `python/.venv/bin/pip install {specs}`")
        return ExitStatus(1)
    emit(f"check-venv-ranges: this venv meets the {len(wanted)} requirements {PYPROJECT} asks")
    return ExitStatus(0)


if __name__ == "__main__":
    sys.exit(reporting(main, Prose("check-venv-ranges")))
