# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""A pytest session started as a child, which reports where it made its test's folder.

The child runs one test from a folder of its own, under an empty configuration
there, so nothing of this suite's configuration reaches it.  Its test writes,
beside itself, the folder pytest was told to make its temporary folders in and
the folder pytest gave the test.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import NamedTuple

from tools._common import CommandWord

# The child's one test: two lines, pytest's root from the environment, then the
# test's own folder.
_REPORTING_TEST = """\
import os
from pathlib import Path


def test_reports_its_folders(tmp_path):
    root = os.environ.get("PYTEST_DEBUG_TEMPROOT", "")
    Path(__file__).with_name("reported").write_text(f"{root}\\n{tmp_path}\\n", encoding="utf-8")
"""


class Reported(NamedTuple):
    """What the child's test saw: pytest's root, and the folder pytest gave it."""

    root: Path
    test_folder: Path


def child_session(folder: Path) -> list[CommandWord]:
    """Write the child's test and configuration in ``folder``; return the command running them."""
    folder.mkdir(parents=True)
    test = folder / "test_reports.py"
    _ = test.write_text(_REPORTING_TEST, encoding="utf-8")
    configuration = folder / "pytest.ini"
    _ = configuration.write_text("[pytest]\n", encoding="utf-8")
    return [
        CommandWord(sys.executable),
        CommandWord("-m"),
        CommandWord("pytest"),
        CommandWord("-q"),
        CommandWord("-p"),
        CommandWord("no:cacheprovider"),
        CommandWord("-c"),
        CommandWord(str(configuration)),
        CommandWord("--rootdir"),
        CommandWord(str(folder)),
        CommandWord(str(test)),
    ]


def reported(folder: Path) -> Reported:
    """Read what the child's test in ``folder`` wrote."""
    root, test_folder = (folder / "reported").read_text(encoding="utf-8").splitlines()
    return Reported(Path(root), Path(test_folder))
