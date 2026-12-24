# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Which modules of the ``tools`` package a program loads, read from a fresh interpreter.

The interpreter that runs a test holds every test's imports, so what a program
loads is asked of a child that imports the program alone.  A test that asks
starts that child, and its mark gives the reason.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from typing import Final, NewType

from tools._common import RelPath

# A module by its dotted name, as ``python -m`` takes it.
ModuleName = NewType("ModuleName", str)

_ROOT: Final = Path(__file__).resolve().parents[2]
_PRINT_THE_FILES: Final = """import importlib, sys
for name in sys.argv[1:]:
    importlib.import_module(name)
for name, module in sorted(sys.modules.items()):
    if (name == "tools" or name.startswith("tools.")) and getattr(module, "__file__", None):
        print(module.__file__)
"""


def loaded_tools(*programs: ModuleName) -> list[RelPath]:
    """Return the path of each ``tools`` module that importing ``programs`` loads."""
    printed = subprocess.run(
        [sys.executable, "-c", _PRINT_THE_FILES, *programs],
        cwd=_ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    return [RelPath(Path(line).relative_to(_ROOT).as_posix()) for line in printed.splitlines()]
