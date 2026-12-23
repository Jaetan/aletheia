# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The C++ trees the sweep configures for their compile databases, and the lanes reading them.

A gate reading a compile database needs the compile commands and the fetched
dependencies' headers, both there once a configure ends, and not the objects,
so it need not wait for a build.  Lanes run beside each other, on one machine
or on several, and a configure rewrites its tree, so no two lanes share one:
each configures a tree of its own under ``cpp/``, with the binding's compilers,
and never builds it.
"""

from __future__ import annotations

from pathlib import Path
from typing import NewType

from tools._run_ci_options import LaneName

# A tree by the name of its directory under cpp/.
CppTree = NewType("CppTree", str)

# clang-tidy, the check of what its database covers and the rules matched on
# the syntax tree, then the gate on what the toolchain's clang-tidy does, which
# reads no database.
LINT_TREE, LINT_LANE = CppTree("build-tidy"), LaneName("cpp-lint")
# The gate on the locals that compile as const and are not.
LOCALS_TREE, LOCALS_LANE = CppTree("build-locals"), LaneName("cpp-locals")
# The reply-place gate, which parses the binding's reader code, and its tests.
DATABASE_TREE, DATABASE_LANE = CppTree("build-database"), LaneName("cpp-database")

# The lanes that take turns: where one sweep runs both, the first starts when
# the second has ended.  clang-tidy and the const-locals gate each keep a clang
# process per CPU, and the memory of one machine need not hold both sets.
RUNS_AFTER = {LOCALS_LANE: LINT_LANE}


def compile_database(tree: CppTree) -> Path:
    """Return the path of a tree's compile database, from the repository root."""
    return Path("cpp") / tree / "compile_commands.json"
