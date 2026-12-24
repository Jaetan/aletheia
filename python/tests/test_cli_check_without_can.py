# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""``aletheia check`` without python-can names the extra that installs it.

The package imports without python-can, its log readers left out, and the check
runner imports the log reader only when it reads a log.  The command runs over a
whole log where python-can cannot be imported: in this process, whose package
holds its log readers, and in a process of its own, whose package was imported
without them.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest
from _cli_check_helpers import (
    FFI_LIB,
    CheckInputs,
    CliRun,
    dbc_text,
    never_exceeds_yaml,
    run_check,
    skip_without_ffi,
)

import aletheia
from aletheia.common_types import ExitStatus, Prose

# Runs ``aletheia check`` with the words after the program's name, in a process
# where importing python-can fails as it does where python-can is not installed.
_WITHOUT_CAN = """
import sys
sys.modules["can"] = None
from aletheia import cli
sys.exit(cli.main(sys.argv[1:]))
"""


# What the command answers there: the install of the can extra, before any frame.
_NAMES_THE_INSTALL = CliRun(
    ExitStatus(2),
    Prose(""),
    Prose("Error: python-can is not installed; install it with pip install 'aletheia[can]'\n"),
)


def _inputs(folder: Path) -> CheckInputs:
    """Write a one-signal DBC, a speed limit and a log of one frame that meets it."""
    dbc = folder / "vehicle.dbc"
    _ = dbc.write_text(
        dbc_text(512, "Vehicle", 'Speed : 0|8@1+ (1,0) [0|255] "kph"'), encoding="utf-8"
    )
    checks = folder / "checks.yaml"
    _ = checks.write_text(
        never_exceeds_yaml("Speed limit", "Speed", "100", "safety"), encoding="utf-8"
    )
    log = folder / "drive.log"
    _ = log.write_text("(0.100000) can0 200#10\n", encoding="utf-8")
    return CheckInputs(log=log, dbc=dbc, checks=checks)


def test_a_run_that_cannot_import_python_can_names_its_install(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The runner imports the log reader itself, whatever the package imported before."""
    skip_without_ffi()
    monkeypatch.setitem(sys.modules, "can", None)
    monkeypatch.delitem(sys.modules, "aletheia.can_log")
    assert run_check(_inputs(tmp_path), monkeypatch) == _NAMES_THE_INSTALL


@pytest.mark.process("only a process of its own can import the package without python-can")
def test_check_without_python_can_names_its_install(tmp_path: Path) -> None:
    """The run ends with exit code 2 and the install of the can extra, before any frame."""
    skip_without_ffi()
    package = Path(aletheia.__file__).parents[1]
    done = subprocess.run(
        [sys.executable, "-c", _WITHOUT_CAN, "check", *_inputs(tmp_path).words()],
        capture_output=True,
        text=True,
        check=False,
        env={**os.environ, "PYTHONPATH": str(package), "ALETHEIA_LIB": str(FFI_LIB)},
    )
    assert (done.returncode, done.stdout, done.stderr) == _NAMES_THE_INSTALL
