# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""A stand-in for gremlins, for the tests of the Go mutation lane.

The lane finds gremlins on the search path, asks Go which release the binary
was built from, and runs it for the report it writes.  Each of the three is
answered in-process here, so no test needs the tool or Go.
"""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass, field
from itertools import pairwise
from pathlib import Path
from typing import TYPE_CHECKING, Final, Literal, TypedDict, cast

import yaml

from tools import mutation_go, mutation_run
from tools.mutation_go import (
    GREMLINS_MODULE,
    BuildInfo,
    FilePattern,
    GremlinsLog,
    GremlinsVersion,
    pinned_gremlins,
)
from tools.mutation_go_report import (
    GoMutant,
    GremlinsStatus,
    PackageFile,
    spell_gremlins_report,
)
from tools.mutation_report import (
    LineNumber,
    MutantCount,
    MutationReport,
    MutatorName,
    Observed,
    SourceLine,
)

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Mapping

    import pytest

    from tools._common import CommandWord, EnvName, EnvValue, RelPath
    from tools.mutation_go import Binding

# The programs the lane looks up on the search path, and the directory holding them.
type Program = Literal["go", "gremlins"]
_BIN: Final = Path("/x")
GREMLINS: Final = _BIN / "gremlins"

_Unleash = TypedDict("_Unleash", {"exclude-files": list[FilePattern]}, total=False)


class _Config(TypedDict, total=False):
    unleash: _Unleash


@dataclass(frozen=True)
class GremlinsCall:
    """One run of gremlins: its words, directory and variables, and the sources it mutated."""

    words: list[CommandWord]
    cwd: Path
    env: dict[EnvName, EnvValue]
    sources: dict[PackageFile, Prose]

    @property
    def dry(self) -> bool:
        """Whether the run was a dry run, which tests nothing."""
        return "--dry-run" in self.words


@dataclass
class Gremlins:
    """gremlins as the lane runs it, under the one configuration file its command names.

    Each run makes one mutant at the first line of every source of the package
    its configuration does not hold out, and gives it ``swept``, or
    ``RUNNABLE`` in a dry run.  The run ``failing`` names ends at one and
    writes no report, as the tool does where the package's own tests fail.
    ``unlisted`` is a source a dry run makes no mutant in.
    """

    swept: GremlinsStatus = "KILLED"
    unlisted: PackageFile | None = None
    failing: Literal["sweep", "dry run"] | None = None
    calls: list[GremlinsCall] = field(default_factory=list[GremlinsCall])

    def __call__(
        self, cmd: list[CommandWord], *, cwd: Path, env: Mapping[EnvName, EnvValue]
    ) -> subprocess.CompletedProcess[GremlinsLog]:
        """Record the run, write its report and answer with a line of its log."""
        config, report = (_after(cmd, flag) for flag in ("--config", "--output"))
        document = cast("_Config", yaml.safe_load(config.read_text(encoding="utf-8")))
        held = [re.compile(p) for p in document.get("unleash", {}).get("exclude-files", [])]
        sources = {
            PackageFile(path.name): Prose(path.read_text(encoding="utf-8"))
            for path in sorted((cwd / "aletheia").glob("*.go"))
            if not path.name.endswith("_test.go")
            and not any(pattern.search(path.name) for pattern in held)
        }
        call = GremlinsCall(cmd, cwd, dict(env), sources)
        self.calls.append(call)
        run = "dry run" if call.dry else "sweep"
        said = GremlinsLog(f"{run} of {', '.join(sources)}\n")
        if run == self.failing:
            return subprocess.CompletedProcess(cmd, 1, said, GremlinsLog("the tests failed\n"))
        made = spell_gremlins_report(tuple(self._mutants(call)))
        _ = report.write_text(json.dumps(made), encoding="utf-8")
        return subprocess.CompletedProcess(cmd, 0, said, GremlinsLog(""))

    def _mutants(self, call: GremlinsCall) -> list[GoMutant]:
        return [
            GoMutant(
                name,
                LineNumber(1),
                MutatorName("CONDITIONALS_NEGATION"),
                "RUNNABLE" if call.dry else self.swept,
                SourceLine(text.split("\n")[0]),
            )
            for name, text in call.sources.items()
            if not (call.dry and name == self.unlisted)
        ]


def one_killed(binding: Binding, log: Prose, file: RelPath) -> MutationReport:
    """Spell the lane's report of a sweep that made one mutant, in ``file``, and killed it."""
    observed = Observed(
        timeouts=0,
        generated=MutantCount(1),
        not_covered=MutantCount(0),
        mutated_files=frozenset({file}),
    )
    return MutationReport(binding, "gremlins", 1, 0, log, observed=observed)


def failed_census(binding: Binding, log: Prose, listed: Prose) -> MutationReport:
    """Spell the refusal of a sweep whose dry run, over the sources ``listed``, ended at one."""
    error = Prose(
        "the dry run that takes the census ended at exit 1\n"
        + f"dry run of {listed}\nthe tests failed\n"
    )
    return MutationReport(binding, "gremlins", 0, 0, log, error=error)


def _after(cmd: list[CommandWord], flag: Literal["--config", "--output"]) -> Path:
    """Read the path a command gives ``flag``, which it names once."""
    [path] = [Path(after) for before, after in pairwise(cmd) if before == flag]
    return path


def built_from(version: GremlinsVersion) -> BuildInfo:
    """Spell what ``go version -m`` prints of a gremlins of that release."""
    module = f"{GREMLINS_MODULE}\tv{version}\th1:x="
    return BuildInfo(f"{GREMLINS}: go1.27.1\n\tpath\t{GREMLINS_MODULE}/cmd\n\tmod\t{module}\n")


def install_gremlins(
    monkeypatch: pytest.MonkeyPatch,
    *,
    info: BuildInfo | None = None,
    missing: Program | None = None,
) -> Gremlins:
    """Stand ``Gremlins`` in for the tool, of the pinned release unless ``info`` says otherwise.

    ``missing`` is a program the search path does not hold.
    """
    if info is None:
        pinned = pinned_gremlins()
        assert pinned is not None
        info = built_from(pinned)
    printed = info

    def find(name: Program) -> Path:
        if name == missing:
            msg = f"required executable not found on PATH: {name}"
            raise RuntimeError(msg)
        return _BIN / name

    def build_info(cmd: list[CommandWord]) -> subprocess.CompletedProcess[BuildInfo]:
        assert [str(word) for word in cmd] == [str(_BIN / "go"), "version", "-m", str(GREMLINS)]
        return subprocess.CompletedProcess(cmd, 0, printed)

    gremlins = Gremlins()
    monkeypatch.setattr(mutation_go, "find_executable", find)
    monkeypatch.setattr(mutation_go, "run_capture", build_info)
    monkeypatch.setattr(mutation_run, "run_streaming", gremlins)
    monkeypatch.setattr(mutation_run, "run_capture", gremlins)
    return gremlins
