# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The C++ toolchain a job installs, and the cache key that names it.

A job installs the toolchain's debs from one cache: the packages its install
step names, built from the upstream versions ``cpp/toolchain/check_upstream.sh``
records.  The cache's key names each package, the runner's release and each
recorded upstream version, so a package added to the install or a row the check
moves names a key no cache holds yet: the job then fills a new cache from the
archives, and every cache whose key holds the toolchain's moves with it.
"""

from __future__ import annotations

import re
from typing import TYPE_CHECKING, NewType

from _workflows import REPO_ROOT, CacheKey

from tools._toolchain_pins import (
    UPSTREAM_CHECK_FILE,
    SourcePackage,
    UpstreamVersion,
    upstream_rows,
)

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Sequence

# A package as an archive names it, and the packages one install names, in its order.
ArchivePackage = NewType("ArchivePackage", str)
type PackageList = tuple[ArchivePackage, ...]

CHECK = REPO_ROOT / UPSTREAM_CHECK_FILE
# The install step of a job that installs from the toolchain cache: the script, the
# cache's directory, then the packages.
INSTALL = re.compile(r"cpp/toolchain/install\.sh ~/llvm-cache( [a-z0-9.+-]+)+")
# The release of Ubuntu the runners run, which the debs are built for.
_RUNNER_RELEASE = "noble"
# The key's separator, which no Debian package name or version holds.
_SEPARATOR = "_"


def toolchain_rows() -> dict[SourcePackage, UpstreamVersion]:
    """Return each source package the check records, with its upstream version, in its order."""
    text = Prose(CHECK.read_text(encoding="utf-8"))
    return {row.source: row.upstream for row in upstream_rows(text)}


def toolchain_key(installed: Sequence[ArchivePackage]) -> CacheKey:
    """Return the cache key of the toolchain ``installed`` names.

    The key is each package, the runner's release, then ``<source>=<upstream>``
    for each row of the check, joined by underscores.
    """
    rows = (f"{source}={upstream}" for source, upstream in toolchain_rows().items())
    return CacheKey(_SEPARATOR.join([*installed, _RUNNER_RELEASE, *rows]))
