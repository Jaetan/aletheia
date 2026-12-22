# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The releases the toolchain pin files name, read from their text.

Three files pin the toolchain every build uses.  ``.go-version`` names the Go
release, ``rust-toolchain.toml`` names the Rust release as its channel, and
``cpp/toolchain/check_upstream.sh`` records the upstream version of each source
package the C++ toolchain is built from, one row per package on the line of its
loop.  Each reader takes a file's text and returns what the file pins, or None
when the text pins nothing it can read, so each caller words its own refusal.
"""

from __future__ import annotations

import re
import tomllib
from typing import TYPE_CHECKING, NamedTuple, NewType

from tools._common import RelPath

if TYPE_CHECKING:
    from aletheia.common_types import Prose

# A release as a pin file names it: three numbers with dots between.
Release = NewType("Release", str)
# A Debian source package, and the upstream version of its build.
SourcePackage = NewType("SourcePackage", str)
UpstreamVersion = NewType("UpstreamVersion", str)

GO_PIN_FILE = RelPath(".go-version")
RUST_PIN_FILE = RelPath("rust-toolchain.toml")
UPSTREAM_CHECK_FILE = RelPath("cpp/toolchain/check_upstream.sh")
# The source package the toolchain's LLVM is built from.
LLVM_SOURCE = SourcePackage("llvm-toolchain-23")

_RELEASE = re.compile(r"\d+\.\d+\.\d+")
# The start of the check's loop line, and one row on it: a source package and its upstream version.
_LOOP = "for entry in "
_ROW = re.compile(r'"([a-z][a-z0-9.+-]*) ([0-9][0-9A-Za-z.+-]*)"')


class UpstreamRow(NamedTuple):
    """A row of the check: a source package and the upstream version its build must have."""

    source: SourcePackage
    upstream: UpstreamVersion


def go_release(text: Prose) -> Release | None:
    """Return the release a ``.go-version`` text names, or None when it names none."""
    release = text.strip()
    return Release(release) if _RELEASE.fullmatch(release) else None


def rust_channel(text: Prose) -> Release | None:
    """Return the release a ``rust-toolchain.toml`` text names as its channel, or None.

    A text that is no TOML, has no ``toolchain`` table, or names as its channel
    something other than a release (``stable``, a number) names none.
    """
    try:
        record = tomllib.loads(text)
    except tomllib.TOMLDecodeError:
        return None
    match record.get("toolchain"):
        case {"channel": str() as channel} if _RELEASE.fullmatch(channel):
            return Release(channel)
        case _:
            return None


def upstream_rows(text: Prose) -> list[UpstreamRow]:
    """Return the rows a ``check_upstream.sh`` text records on its loop's line, in their order."""
    return [
        UpstreamRow(SourcePackage(source), UpstreamVersion(upstream))
        for line in text.splitlines()
        if line.startswith(_LOOP)
        for source, upstream in _ROW.findall(line)
    ]


def llvm_upstream(text: Prose) -> UpstreamVersion | None:
    """Return the upstream version a ``check_upstream.sh`` text records for LLVM.

    None unless the loop records exactly one: a check with none, or with two,
    pins no LLVM.
    """
    found = [row.upstream for row in upstream_rows(text) if row.source == LLVM_SOURCE]
    return found[0] if len(found) == 1 else None
