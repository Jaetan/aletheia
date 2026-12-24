# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The test helpers find the repository's root wherever their file is copied.

The mutation lane runs the suite from mutmut's copy of ``python/`` under
``python/mutants/``, where a file's own ancestors stop one level short of the
repository's root.  A helper that looked for the root through its ancestors
would name a path that is not there, and a test that skips without it would
skip in the lane, killing no mutant.  The helpers take the root from
``_repo_root``, which the lane points at the repository's root.
"""

from __future__ import annotations

import importlib.util
import shutil
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType

import _bench_schema
import _cli_check_helpers
import _stand_in
import _workflows
import pytest
from _repo_root import REPO_ROOT

if TYPE_CHECKING:
    from types import ModuleType

# The name of a helper's module-level path.
_PathName = NewType("_PathName", str)


class _Reach(NamedTuple):
    """A helper, the name of a path it builds from the root, and that path."""

    helper: ModuleType
    name: _PathName
    path: Path


_REACHES = [
    _Reach(_cli_check_helpers, _PathName("FFI_LIB"), REPO_ROOT / "build" / "libaletheia-ffi.so"),
    _Reach(_workflows, _PathName("WORKFLOWS"), REPO_ROOT / ".github" / "workflows"),
    _Reach(_bench_schema, _PathName("SCHEMA"), REPO_ROOT / "benchmarks" / "SCHEMA.yaml"),
    _Reach(_stand_in, _PathName("REPO_ROOT"), REPO_ROOT),
]


@pytest.mark.parametrize("reach", _REACHES, ids=[reach.helper.__name__ for reach in _REACHES])
def test_a_copy_where_the_lane_runs_names_the_repository_s_path(
    tmp_path: Path, reach: _Reach
) -> None:
    """Copied under ``python/mutants/tests/``, a helper names its path under the root."""
    assert reach.helper.__file__ is not None
    source = Path(reach.helper.__file__)
    copy = tmp_path / "python" / "mutants" / "tests" / source.name
    copy.parent.mkdir(parents=True)
    _ = shutil.copyfile(source, copy)
    spec = importlib.util.spec_from_file_location(f"{source.stem}_copy", copy)
    assert spec is not None
    assert spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert getattr(module, reach.name) == reach.path
