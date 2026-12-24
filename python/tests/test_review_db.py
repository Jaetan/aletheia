# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The review archive loads whole through ``tools/review_db.py``.

The tool stops at the first record that breaks the schema, and leaves out a
round whose folder holds no ``round.yaml``, so one such record or folder keeps
its findings from every report.
"""

from __future__ import annotations

from contextlib import closing
from typing import TYPE_CHECKING

from _repo_root import REPO_ROOT

from tools.review_db import build_db

if TYPE_CHECKING:
    import pytest

    from aletheia.common_types import Prose

_ARCHIVE = REPO_ROOT / ".archive" / "reviews"


def test_the_archive_loads_whole(capsys: pytest.CaptureFixture[Prose]) -> None:
    """Each round's folder and each finding's file gives its row, and nothing is passed over."""
    with closing(build_db(REPO_ROOT)) as conn:
        rounds = conn.execute("SELECT id FROM rounds ORDER BY id").fetchall()
        findings = conn.execute("SELECT id FROM findings ORDER BY id").fetchall()
    assert capsys.readouterr().err == ""
    assert rounds == sorted((folder.name.upper(),) for folder in _ARCHIVE.glob("r[0-9]*"))
    assert findings == sorted((file.stem,) for file in _ARCHIVE.glob("r[0-9]*/findings/*.yaml"))
