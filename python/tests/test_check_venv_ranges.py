# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The venv-range gate holds what the venv installs to the tree's ranges.

``tools/check_venv_ranges.py`` reads the requirements of the project's
dependencies and of the extras CI's venvs install, following a requirement on
the project itself, and refuses a distribution outside its range or absent.
These tests drive its reader with planted manifests and its comparison with a
stand-in for the installed metadata, run its ``main`` on a planted tree against
this venv's own metadata, and hold the extras it names to the workflows' installs.
"""

from __future__ import annotations

import importlib.metadata
import re
import tomllib
from typing import TYPE_CHECKING, NewType

import pytest
from _ci_runner import ci_runner
from _workflows import every_job

from tools import check_venv_ranges as ranges
from tools._ci_steps import FAST_STEPS, register_all_steps
from tools._manifests import DistributionName, ExtraName, Requirement, VersionSpec

from aletheia.common_types import ExitStatus, Prose

if TYPE_CHECKING:
    from pathlib import Path

# A planted python/pyproject.toml, and the text the gate prints.
PyprojectText = NewType("PyprojectText", str)
GateOutput = NewType("GateOutput", str)

# A workflow step's editable install of the binding, and the extras it names.
_EDITABLE_INSTALL = re.compile(r"pip install -e 'python/\.\[([a-z,]+)\]'")
# A distribution this venv does not install.
_ABSENT = DistributionName("no-such-distribution-here")
_DEV = Prose("[dev]")


def _asked(where: Prose, name: DistributionName, spec: VersionSpec) -> ranges.Asked:
    """Build one expected requirement, which names no extras."""
    return ranges.Asked(where, Requirement(name, (), spec))


def test_a_requirement_on_the_project_is_followed_to_the_extras_it_names() -> None:
    """The dependencies come first, then dev and mutation, then each extra a self-reference names.

    The self-reference is matched as PEP 503 normalises names and is not
    returned; an extra no installed extra reaches, fuzz here, is not read.
    """
    text = PyprojectText(
        '[project]\nname = "aletheia"\ndependencies = ["base>=1"]\n'
        + "[project.optional-dependencies]\n"
        + 'can = ["python-can>=4.6.1"]\nyaml = ["pyyaml"]\nall = ["aletheia[can,yaml]"]\n'
        + 'dev = ["Aletheia[all]", "pytest>=9.2.0,<10"]\nmutation = ["mutmut==3.8.1"]\n'
        + 'fuzz = ["atheris>=3.1.0,<4"]\n'
    )
    assert ranges.asked(Prose(text)) == [
        _asked(Prose("its dependencies"), DistributionName("base"), VersionSpec(">=1")),
        _asked(_DEV, DistributionName("pytest"), VersionSpec(">=9.2.0,<10")),
        _asked(Prose("[mutation]"), DistributionName("mutmut"), VersionSpec("==3.8.1")),
        _asked(Prose("[can]"), DistributionName("python-can"), VersionSpec(">=4.6.1")),
        _asked(Prose("[yaml]"), DistributionName("pyyaml"), VersionSpec("")),
    ]


def test_each_extra_is_read_once_when_self_references_form_a_cycle() -> None:
    """An extra a self-reference names again is not read twice, and the walk ends."""
    text = PyprojectText(
        '[project]\nname = "aletheia"\n[project.optional-dependencies]\n'
        + 'all = ["aletheia[dev]", "pyyaml"]\ndev = ["aletheia[all]", "ruff>=0.17.6,<0.18"]\n'
        + "mutation = []\n"
    )
    assert ranges.asked(Prose(text)) == [
        _asked(_DEV, DistributionName("ruff"), VersionSpec(">=0.17.6,<0.18")),
        _asked(Prose("[all]"), DistributionName("pyyaml"), VersionSpec("")),
    ]


def test_an_extra_two_lists_name_is_read_once() -> None:
    """An installed extra a self-reference also names gives its requirements once."""
    text = PyprojectText(
        '[project]\nname = "aletheia"\n[project.optional-dependencies]\n'
        + 'dev = ["aletheia[mutation]", "ruff>=0.17.6,<0.18"]\nmutation = ["mutmut==3.8.1"]\n'
    )
    assert ranges.asked(Prose(text)) == [
        _asked(_DEV, DistributionName("ruff"), VersionSpec(">=0.17.6,<0.18")),
        _asked(Prose("[mutation]"), DistributionName("mutmut"), VersionSpec("==3.8.1")),
    ]


def test_a_dependency_on_the_project_itself_is_followed_too() -> None:
    """The gate reads the extras a dependency on the project names, as pip installs them."""
    text = PyprojectText(
        '[project]\nname = "aletheia"\ndependencies = ["aletheia[can]"]\n'
        + "[project.optional-dependencies]\n"
        + 'can = ["python-can>=4.6.1"]\ndev = []\nmutation = []\n'
    )
    assert ranges.asked(Prose(text)) == [
        _asked(Prose("[can]"), DistributionName("python-can"), VersionSpec(">=4.6.1"))
    ]


@pytest.mark.parametrize(
    ("text", "refusal"),
    [
        (
            PyprojectText(
                '[project]\nname = "aletheia"\n[project.optional-dependencies]\ndev = []\n'
            ),
            Prose("python/pyproject.toml declares no [mutation] extra"),
        ),
        (
            PyprojectText(
                '[project]\nname = "aletheia"\n[project.optional-dependencies]\n'
                + 'dev = ["aletheia[nope]"]\nmutation = []\n'
            ),
            Prose("python/pyproject.toml declares no [nope] extra"),
        ),
        (
            PyprojectText(
                '[project]\nname = "aletheia"\n[project.optional-dependencies]\n'
                + "dev = [\"pkg; python_version<'4'\"]\nmutation = []\n"
            ),
            Prose(
                "python/pyproject.toml: cannot read the requirement"
                + " \"pkg; python_version<'4'\" in [dev]"
            ),
        ),
    ],
    ids=["an installed extra undeclared", "a named extra undeclared", "a marker"],
)
def test_an_extra_or_requirement_it_cannot_read_is_refused_by_name(
    text: PyprojectText, refusal: Prose
) -> None:
    """An extra the walk reaches undeclared, or a requirement it cannot read, raises naming it."""
    with pytest.raises(ranges.UnreadManifestError) as raised:
        _ = ranges.asked(Prose(text))
    assert str(raised.value) == refusal


@pytest.mark.parametrize(
    ("spec", "have", "refused"),
    [
        (VersionSpec(">=23.1.8,<23.2"), ranges.InstalledVersion("23.1.5"), True),
        (VersionSpec(">=23.1.8,<23.2"), ranges.InstalledVersion("23.1.8"), False),
        (VersionSpec(">=23.1.8,<23.2"), ranges.InstalledVersion("23.2.0"), True),
        (VersionSpec("==6.170.17"), ranges.InstalledVersion("6.170.18"), True),
        (VersionSpec("==3.8.1"), ranges.InstalledVersion("3.8.1"), False),
        (VersionSpec(">=1.0,<2"), ranges.InstalledVersion("1.1rc1"), False),
        (VersionSpec(""), ranges.InstalledVersion("0.1"), False),
        (VersionSpec(""), None, True),
        (VersionSpec(">=1.0,<2"), None, True),
    ],
)
def test_a_distribution_outside_its_range_or_absent_is_unmet(
    spec: VersionSpec, have: ranges.InstalledVersion | None, *, refused: bool
) -> None:
    """The installed version is held to the range, a pre-release inside it met, an absence unmet."""
    wanted = [_asked(_DEV, DistributionName("tool"), spec)]

    def installed(name: DistributionName) -> ranges.InstalledVersion | None:
        assert name == DistributionName("tool")
        return have

    assert ranges.unmet(wanted, installed) == (wanted if refused else [])


def _run(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, text: PyprojectText) -> ExitStatus:
    """Run the gate's ``main`` on a tree holding ``text`` as its pyproject."""
    (tmp_path / "python").mkdir()
    _ = (tmp_path / "python" / "pyproject.toml").write_text(text, encoding="utf-8")
    monkeypatch.setattr(ranges, "REPO_ROOT", tmp_path)
    return ranges.main([])


def _extras(dev: PyprojectText, mutation: PyprojectText) -> PyprojectText:
    """Return a pyproject whose dev and mutation extras hold the given requirement lists."""
    return PyprojectText(
        '[project]\nname = "aletheia"\n[project.optional-dependencies]\n'
        + f"dev = [{dev}]\nmutation = [{mutation}]\n"
    )


def test_a_venv_meeting_every_range_passes_and_says_how_many(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """Every requirement met by this venv: exit 0, and the count of requirements held."""
    text = _extras(PyprojectText('"packaging>=1"'), PyprojectText('"packaging"'))
    status = _run(tmp_path, monkeypatch, text)
    assert (status, GateOutput(capsys.readouterr().out)) == (
        ExitStatus(0),
        GateOutput(
            "check-venv-ranges: this venv meets the 2 requirements python/pyproject.toml asks\n"
        ),
    )


def test_a_floor_above_the_installed_version_and_an_absent_distribution_are_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """Each unmet requirement is named with what is installed, then one install brings all in."""
    have = importlib.metadata.version("packaging")
    text = _extras(PyprojectText('"packaging>=999"'), PyprojectText(f'"{_ABSENT}>=1"'))
    status = _run(tmp_path, monkeypatch, text)
    assert (status, GateOutput(capsys.readouterr().out)) == (
        ExitStatus(1),
        GateOutput(
            "check-venv-ranges: python/pyproject.toml asks packaging>=999 in [dev],"
            + f" and {have} is installed\n"
            + f"check-venv-ranges: python/pyproject.toml asks {_ABSENT}>=1 in [mutation],"
            + " and it is not installed\n"
            + "check-venv-ranges: run"
            + f" `python/.venv/bin/pip install 'packaging>=999' '{_ABSENT}>=1'`\n"
        ),
    )


def test_a_manifest_it_cannot_read_exits_2_naming_why(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[Prose]
) -> None:
    """No TOML, an undeclared extra or no file at all: exit 2 with the reason, nothing held."""
    text = PyprojectText("[project\n")
    with pytest.raises(tomllib.TOMLDecodeError) as raised:
        _ = tomllib.loads(text)
    assert (_run(tmp_path, monkeypatch, text), GateOutput(capsys.readouterr().out)) == (
        ExitStatus(2),
        GateOutput(f"check-venv-ranges: python/pyproject.toml: {raised.value}\n"),
    )
    pyproject = tmp_path / "python" / "pyproject.toml"
    _ = pyproject.write_text(
        '[project]\nname = "aletheia"\n[project.optional-dependencies]\ndev = []\n',
        encoding="utf-8",
    )
    assert (ranges.main([]), GateOutput(capsys.readouterr().out)) == (
        ExitStatus(2),
        GateOutput("check-venv-ranges: python/pyproject.toml declares no [mutation] extra\n"),
    )
    pyproject.unlink()
    assert (ranges.main([]), GateOutput(capsys.readouterr().out)) == (
        ExitStatus(2),
        GateOutput(
            "check-venv-ranges: python/pyproject.toml: [Errno 2] No such file or directory:"
            + f" '{pyproject}'\n"
        ),
    )


def test_the_extras_it_holds_are_the_ones_the_workflows_install() -> None:
    """Every workflow's editable install of the binding names exactly the extras the gate reads."""
    installed = {
        ExtraName(extra)
        for job in every_job()
        for step in job.steps
        for found in _EDITABLE_INSTALL.finditer(step.get("run", ""))
        for extra in found[1].split(",")
    }
    assert installed == set(ranges.INSTALLED_EXTRAS)


def test_the_commit_hook_and_every_sweep_run_the_gate(tmp_path: Path) -> None:
    """The step sits in the fast tier and runs the module from the tree's root."""
    runner = ci_runner(tmp_path)
    register_all_steps(runner, ["cabal", "run", "shake", "--"], runner.opts)
    registered = [
        (step.cmd, step.cwd) for step in runner.registered_steps if step.name == "check-venv-ranges"
    ]
    assert registered == [([runner.python, "-m", "tools.check_venv_ranges"], runner.repo_root)]
    assert "check-venv-ranges" in FAST_STEPS
