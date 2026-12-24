# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Tests for the Go lane's run of gremlins, and for the gate over what it reports.

The sweep runs in a copy of the tree as it stands, handed the tree's own
kernel, the copy's configuration file by name, a report to write and none of
the caller's gremlins settings, with the workspace off and the doc-example
harness and the Example functions skipped.  A dry run after it, which runs the
unmutated tests once more, takes the census the sweep is held to.  The lane
runs the release of gremlins the record pins and no other.  A run that ends in
an error, leaves no report, is off its census or leaves a mutant no figure of
the record counts is a refusal that says so, its log kept.  The verdict refuses
a run with more not-covered mutants than the record, one without a mutant in a
file the ``hot_path`` names, and a record the run has outgrown with fewer.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import TYPE_CHECKING, Final

import pytest
from _gremlins import (
    GREMLINS,
    Gremlins,
    built_from,
    failed_census,
    install_gremlins,
    one_killed,
)
from _scratch_copies import install as install_copies

from tools import mutation_run
from tools._common import EnvName, EnvValue, RelPath
from tools._documents import table
from tools.mutation_go import (
    GO_CENSUS,
    GO_CONFIG,
    GO_LANE,
    GO_RAW_LOG,
    GO_REPORT,
    GO_STAGE_ENV,
    BuildInfo,
    GremlinsLog,
    GremlinsVersion,
    ShortSha,
    check_gremlins,
    go_survivor_rows,
    gremlins_version,
    held_to_census,
    pinned_gremlins,
    sweep_report,
    without_gremlins_settings,
)
from tools.mutation_go_report import (
    GoMutant,
    GoMutants,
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
    RowText,
    SourceLine,
    load_spec,
)

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from _gremlins import Program

    from tools.mutation_report import Baseline, BindingSpec, DriftStatus, LedgerRow, Spec

_LOG: Final = GremlinsLog("what gremlins printed\n")
_CLIENT: Final = PackageFile("client.go")
_CLIENT_PATH: Final = RelPath("go/aletheia/client.go")


def _mutants(status: GremlinsStatus, count: MutantCount, file: PackageFile = _CLIENT) -> GoMutants:
    """Build that many mutants of ``file`` with one status, each on a line of its own."""
    return tuple(
        GoMutant(
            file,
            LineNumber(line),
            MutatorName("INVERT_LOGICAL"),
            status,
            SourceLine("\tif a && b {"),
        )
        for line in range(1, count + 1)
    )


# A sweep with a different number of mutants of each status its tests can give.
_JUDGED: Final[GoMutants] = (
    *_mutants("KILLED", MutantCount(7)),
    *_mutants("LIVED", MutantCount(1)),
    *_mutants("NOT COVERED", MutantCount(3)),
    *_mutants("TIMED OUT", MutantCount(2)),
    *_mutants("RUN TIMED OUT", MutantCount(4)),
    *_mutants("NOT VIABLE", MutantCount(5)),
)


def _spec(baseline: Baseline) -> dict[str, BindingSpec]:
    return {"go": {"baseline": {"survivors": 0, **baseline}}}


def _report(
    *, not_covered: MutantCount | None = None, timeouts: MutantCount | None = None
) -> MutationReport:
    """Build a run without a survivor, with that many mutants not covered and timed out."""
    observed = Observed(timeouts=timeouts, not_covered=not_covered)
    return MutationReport("go", "gremlins", 721, 0, "", observed=observed)


def test_a_sweep_is_reported_by_what_became_of_its_mutants() -> None:
    """Killed and lived are the lane's counts, both ways to time out are one, and all is made."""
    other = _mutants("KILLED", MutantCount(1), PackageFile("yaml.go"))
    assert sweep_report((*_JUDGED, *other), _LOG) == MutationReport(
        "go",
        "gremlins",
        8,
        1,
        _LOG,
        observed=Observed(
            timeouts=6,
            generated=MutantCount(23),
            not_covered=MutantCount(3),
            mutated_files=frozenset({_CLIENT_PATH, RelPath("go/aletheia/yaml.go")}),
        ),
    )


@pytest.mark.parametrize(
    ("mutants", "said"),
    [
        (Prose("the report does not read"), Prose("the report does not read")),
        ((), Prose("gremlins made no mutant")),
        *(
            (
                (*_JUDGED, *_mutants(status, MutantCount(1))),
                Prose(f"gremlins gave no verdict on {status} INVERT_LOGICAL at client.go:1"),
            )
            for status in ("SKIPPED", "ERRORED", "FLAKY", "RUNNABLE")
        ),
    ],
    ids=["unread", "no-mutant", "skipped", "errored", "flaky", "runnable"],
)
def test_a_sweep_without_a_verdict_is_refused_with_why(
    mutants: GoMutants | Prose, said: Prose
) -> None:
    """A report that does not read, an empty sweep and an unjudged mutant give no count."""
    assert sweep_report(mutants, _LOG) == MutationReport("go", "gremlins", 0, 0, _LOG, error=said)


@pytest.mark.parametrize(
    ("observed", "status"),
    [
        (MutantCount(4), "regression"),
        (MutantCount(3), "ok"),
        (MutantCount(2), "stale"),
        (None, "stale"),
    ],
)
def test_the_not_covered_count_is_held_both_ways(
    observed: MutantCount | None, status: DriftStatus
) -> None:
    """More of them is a line that lost its test; fewer, or no count, is a stale record."""
    entry = mutation_run.drift_for(
        _report(not_covered=observed), _spec({"not_covered": MutantCount(3)})
    )
    assert entry == {
        "status": status,
        "observed_survivors": 0,
        "baseline_survivors": 0,
        "observed_not_covered": observed,
        "baseline_not_covered": 3,
    }


def test_a_record_without_the_count_holds_nothing() -> None:
    """A record that carries no count does not judge the run's."""
    entry = mutation_run.drift_for(_report(not_covered=MutantCount(9)), _spec({}))
    assert entry == {"status": "ok", "observed_survivors": 0, "baseline_survivors": 0}


def test_the_timeout_ceiling_is_read_before_the_count() -> None:
    """A run that timed out on nearly everything is refused whatever else it reports."""
    rep = _report(not_covered=MutantCount(0), timeouts=MutantCount(632))
    entry = mutation_run.drift_for(
        rep, _spec({"timeout_ceiling": 50, "not_covered": MutantCount(0)})
    )
    assert entry == {
        "status": "regression",
        "observed_survivors": 0,
        "observed_timeouts": 632,
        "timeout_ceiling": 50,
    }


def test_a_sweep_that_mostly_timed_out_is_refused() -> None:
    """A mutant whose tests did not end is neither killed nor lived, so the counts read clean."""
    mutants = (
        *_mutants("KILLED", MutantCount(39)),
        *_mutants("NOT COVERED", MutantCount(102)),
        *_mutants("TIMED OUT", MutantCount(600)),
        *_mutants("RUN TIMED OUT", MutantCount(22)),
    )
    entry = mutation_run.drift_for(
        sweep_report(mutants, _LOG), _spec({"timeout_ceiling": 0, "total_mutants": 39})
    )
    assert entry == {
        "status": "regression",
        "observed_survivors": 0,
        "observed_timeouts": 622,
        "timeout_ceiling": 0,
    }


@pytest.mark.parametrize(
    ("timeouts", "status"), [(MutantCount(3), "regression"), (MutantCount(2), "ok")]
)
def test_the_ceiling_is_the_edge(timeouts: MutantCount, status: DriftStatus) -> None:
    """One timeout past the ceiling is refused; a run at it that matches the record is taken."""
    entry = mutation_run.drift_for(_report(timeouts=timeouts), _spec({"timeout_ceiling": 2}))
    assert entry["status"] == status


def test_the_record_s_own_figures_pass_the_gate_they_record() -> None:
    """The Go baseline, spelled as the mutants of a sweep, is a run the lane takes."""
    block = load_spec().get("bindings", {}).get("go", {})
    record = block.get("baseline", {})
    hot = [PackageFile(Path(path).name) for path in block.get("hot_path", [])]
    judged, survivors = record.get("total_mutants", 0), record.get("survivors", 0)
    uncovered = record.get("not_covered", MutantCount(0))
    made = record.get("generated", MutantCount(0))
    mutants = (
        *(mutant for file in hot for mutant in _mutants("KILLED", MutantCount(1), file)),
        *_mutants("KILLED", MutantCount(judged - survivors - len(hot))),
        *_mutants("LIVED", MutantCount(survivors)),
        *_mutants("NOT COVERED", uncovered),
        *_mutants("NOT VIABLE", MutantCount(made - judged - uncovered)),
    )
    entry = mutation_run.drift_for(sweep_report(mutants, _LOG), load_spec().get("bindings", {}))
    assert entry["status"] == "ok"


def test_a_hot_path_file_the_sweep_left_out_fails_the_lane() -> None:
    """A file the sweep made no mutant in is named, though the survivors are the record's."""
    other = RelPath("go/aletheia/yaml.go")
    entry = mutation_run.drift_for(
        sweep_report(_JUDGED, _LOG),
        {"go": {"baseline": {"survivors": 1}, "hot_path": [_CLIENT_PATH, other]}},
    )
    assert entry == {
        "status": "regression",
        "observed_survivors": 1,
        "baseline_survivors": 1,
        "hot_path_without_mutants": [other],
    }


# The gremlins the lane runs is of the release the record pins.

_PIN: Final = GremlinsVersion("0.10.0")
_INSTALL: Final = "go install github.com/go-gremlins/gremlins/cmd/gremlins@v0.10.0"


def test_the_release_is_the_one_go_recorded_in_the_binary() -> None:
    """The module's own line names it: not a dependency's, nor another program's module."""
    dependency = BuildInfo("\tdep\tgithub.com/go-gremlins/gremlins\tv9.9.9\th1:x=\n")
    assert gremlins_version(BuildInfo(dependency + built_from(_PIN))) == "0.10.0"
    assert gremlins_version(dependency) is None
    assert gremlins_version(BuildInfo("\tmod\texample.com/gremlins\tv0.10.0\th1:x=\n")) is None


def test_the_pinned_release_is_taken(monkeypatch: pytest.MonkeyPatch) -> None:
    """A gremlins of the release the record pins is the one the lane runs."""
    _ = install_gremlins(monkeypatch, info=built_from(_PIN))
    assert check_gremlins(_PIN) == GREMLINS


@pytest.mark.parametrize(
    ("info", "said"),
    [
        (built_from(GremlinsVersion("0.6.0")), "0.6.0"),
        (built_from(GremlinsVersion("0.10.0-rc1")), "0.10.0-rc1"),
        (BuildInfo("/x/gremlins: could not read Go build info\n"), "of no release"),
    ],
    ids=["older", "candidate", "not-go"],
)
def test_another_release_is_refused(
    monkeypatch: pytest.MonkeyPatch, info: BuildInfo, said: Prose
) -> None:
    """A gremlins of any other release, or of none, is refused with the pinned one's install."""
    _ = install_gremlins(monkeypatch, info=info)
    assert check_gremlins(_PIN) == (
        f"gremlins {said} is installed where the record pins 0.10.0: `{_INSTALL}`"
    )


@pytest.mark.parametrize("missing", ["go", "gremlins"])
def test_a_program_that_is_not_installed_is_refused(
    monkeypatch: pytest.MonkeyPatch, missing: Program
) -> None:
    """Without Go nothing says which release the binary is, and without gremlins nothing sweeps."""
    _ = install_gremlins(monkeypatch, missing=missing)
    assert check_gremlins(_PIN) == (
        f"required executable not found on PATH: {missing}; gremlins is installed by `{_INSTALL}`"
    )


# The sweep itself.


def _go_repo(root: Path) -> Path:
    """Plant a tree whose Go source reads as edited, with a configuration and a built kernel."""
    source = root / "go" / "aletheia" / "client.go"
    source.parent.mkdir(parents=True)
    _ = source.write_text("uncommitted edit\n", encoding="utf-8")
    _ = (root / GO_CONFIG).write_text("unleash:\n  test-selection: false\n", encoding="utf-8")
    (root / "build").mkdir()
    _ = (root / "build" / "libaletheia-ffi.so").write_bytes(b"")
    return root.resolve()


def _artifacts(tmp_path: Path) -> Path:
    """Make the directory a run leaves its files in."""
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    return artifacts


def _lane(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> Gremlins:
    """Stand in for the tool, and point the lane at a planted tree, whole-package stage."""
    monkeypatch.setattr(mutation_run, "REPO_ROOT", _go_repo(tmp_path / "repo"))
    monkeypatch.delenv(GO_STAGE_ENV, raising=False)
    return install_gremlins(monkeypatch)


def test_the_sweep_runs_in_a_copy_of_the_tree(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The tool runs in the copy's go/ with the tree's kernel, and the lane reads its report."""
    gremlins = _lane(monkeypatch, tmp_path)
    artifacts = _artifacts(tmp_path)
    copies = install_copies(monkeypatch, tmp_path / "copies")
    for name in ("ALETHEIA_REPO_ROOT", "ALETHEIA_LIB", "GOWORK"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("GOFLAGS", "-mod=mod")
    repo = mutation_run.REPO_ROOT
    report = mutation_run.run_go(artifacts)
    log = Prose("sweep of client.go\n")
    assert report == one_killed(GO_LANE, log, _CLIENT_PATH)
    assert (artifacts / GO_RAW_LOG).read_text(encoding="utf-8") == log
    assert copies.asked == [repo]
    [copy] = copies.made
    [seen, dry] = gremlins.calls
    assert seen.cwd == copy / "go"
    assert not copy.is_relative_to(repo)
    assert not copy.exists()
    assert seen.words == [
        str(GREMLINS),
        "unleash",
        "--config",
        str(copy / GO_CONFIG),
        "--output",
        str(artifacts / GO_REPORT),
        "./aletheia",
    ]
    assert dry.words == [
        *seen.words[:-2],
        str(artifacts / GO_CENSUS),
        "--dry-run",
        "./aletheia",
    ]
    assert (dry.cwd, dry.env) == (seen.cwd, seen.env)
    assert seen.sources == {"client.go": "uncommitted edit\n"}
    assert {
        name: seen.env.get(EnvName(name))
        for name in ("ALETHEIA_REPO_ROOT", "ALETHEIA_LIB", "GOWORK", "GOFLAGS")
    } == {
        "ALETHEIA_REPO_ROOT": None,
        "ALETHEIA_LIB": str(repo / "build" / "libaletheia-ffi.so"),
        "GOWORK": "off",
        "GOFLAGS": r"-mod=mod -skip=^(TestDocExamples|Example\w*)$",
    }


def test_the_workspace_is_off_whatever_the_caller_set(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A workspace the caller's shell names does not reach the sweep."""
    gremlins = _lane(monkeypatch, tmp_path)
    _ = install_copies(monkeypatch, tmp_path / "copies")
    monkeypatch.setenv("GOWORK", "/elsewhere/go.work")
    assert mutation_run.run_go(_artifacts(tmp_path)).error is None
    assert [call.env[EnvName("GOWORK")] for call in gremlins.calls] == ["off", "off"]


def test_no_variable_gremlins_reads_a_setting_from_reaches_the_sweep(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The caller's ``GREMLINS_`` variables are dropped, and every other variable is kept.

    gremlins reads a setting from ``GREMLINS_<KEY>`` ahead of the configuration
    file; the tests gremlins runs read the rest of the environment as the
    caller set it.
    """
    gremlins = _lane(monkeypatch, tmp_path)
    _ = install_copies(monkeypatch, tmp_path / "copies")
    monkeypatch.setenv("GREMLINS_MUTANTS_INVERT_LOGICAL_ENABLED", "false")
    monkeypatch.setenv("GREMLINS_UNLEASH_TIMEOUT_COEFFICIENT", "3")
    assert mutation_run.run_go(_artifacts(tmp_path)).error is None
    [seen, dry] = gremlins.calls
    assert not {name for name in seen.env if name.startswith("GREMLINS_")}
    assert EnvName("PATH") in seen.env
    assert dry.env == seen.env


def test_a_variable_is_dropped_only_where_it_names_a_gremlins_setting() -> None:
    """A setting's variable is ``GREMLINS_`` and the key; a name only beginning alike is kept."""
    caller = {
        EnvName(name): EnvValue(value)
        for name, value in (
            ("GREMLINS_MUTANTS_INVERT_LOGICAL_ENABLED", "false"),
            ("GREMLINS_SILENT", "1"),
            ("GREMLINS", "kept"),
            ("GREMLINSNOT_A_SETTING", "kept"),
            ("PATH", "/usr/bin"),
        )
    }
    assert without_gremlins_settings(caller) == {
        "GREMLINS": "kept",
        "GREMLINSNOT_A_SETTING": "kept",
        "PATH": "/usr/bin",
    }


def test_the_sweep_s_flags_are_the_whole_goflags_when_none_was_set() -> None:
    """With no GOFLAGS of the caller's, the skip of the harness and the examples is all."""
    flags = mutation_run.go_sweep_goflags(mutation_run.GoFlags(""))
    assert flags == r"-skip=^(TestDocExamples|Example\w*)$"


def test_a_sweep_that_ends_in_an_error_is_refused_with_its_log_kept(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Gremlins exits at one where the package's own tests fail, and its log says which."""
    gremlins = _lane(monkeypatch, tmp_path)
    gremlins.failing = "sweep"
    _ = install_copies(monkeypatch, tmp_path / "copies")
    artifacts = _artifacts(tmp_path)
    log = "sweep of client.go\n"
    assert mutation_run.run_go(artifacts) == MutationReport(
        "go", "gremlins", 0, 0, log, error="gremlins ended at exit 1"
    )
    assert (artifacts / GO_RAW_LOG).read_text(encoding="utf-8") == log


def test_a_sweep_whose_tests_no_longer_pass_after_it_is_refused(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Tests that broke under the sweep read as kills, and an earlier run's census hides nothing."""
    gremlins = _lane(monkeypatch, tmp_path)
    _ = install_copies(monkeypatch, tmp_path / "copies")
    artifacts = _artifacts(tmp_path)
    assert mutation_run.run_go(artifacts).error is None
    assert (artifacts / GO_CENSUS).is_file()
    gremlins.failing = "dry run"
    log = Prose("sweep of client.go\n")
    assert mutation_run.run_go(artifacts) == failed_census(GO_LANE, log, Prose("client.go"))
    assert (artifacts / GO_RAW_LOG).read_text(encoding="utf-8") == log


def test_a_sweep_off_its_census_is_refused_by_file(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The dry run lists what a sweep of the same tree makes; another list is another tree."""
    gremlins = _lane(monkeypatch, tmp_path)
    gremlins.unlisted = _CLIENT
    _ = install_copies(monkeypatch, tmp_path / "copies")
    assert mutation_run.run_go(_artifacts(tmp_path)).error == (
        "the sweep is off the census taken after it: go/aletheia/client.go: swept 1, census 0"
    )


def test_a_whole_sweep_is_held_to_its_census_file_by_file() -> None:
    """The census's own mutants pass; a file off its count is named, whichever run lists it."""
    yaml = _mutants("KILLED", MutantCount(1), PackageFile("yaml.go"))
    census = (*_JUDGED, *yaml)
    unread = Prose("go-gremlins.json does not read as a gremlins report: cut short")
    assert held_to_census(census, census) == census
    assert held_to_census(unread, census) == unread
    assert held_to_census(yaml, census) == (
        "the sweep is off the census taken after it: go/aletheia/client.go: swept 0, census 22"
    )
    assert held_to_census((*census, *yaml), _JUDGED) == (
        "the sweep is off the census taken after it: go/aletheia/yaml.go: swept 2, census 0"
    )


def test_a_mutant_a_comment_suppresses_ends_the_lane_by_name(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Gremlins exits at zero over a suppressed mutant, and the lane does not."""
    gremlins = _lane(monkeypatch, tmp_path)
    gremlins.swept = "SKIPPED"
    _ = install_copies(monkeypatch, tmp_path / "copies")
    report = mutation_run.run_go(_artifacts(tmp_path))
    assert report.error == (
        "gremlins gave no verdict on SKIPPED CONDITIONALS_NEGATION at client.go:1"
    )


def test_a_gremlins_of_another_release_never_sweeps(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The lane's report is the refusal of the release, before a copy is made."""
    _ = _lane(monkeypatch, tmp_path)
    other = built_from(GremlinsVersion("0.6.0"))
    gremlins = install_gremlins(monkeypatch, info=other)
    copies = install_copies(monkeypatch, tmp_path / "copies")
    report = mutation_run.run_go(_artifacts(tmp_path))
    assert report.error == check_gremlins(pinned_gremlins())
    assert not gremlins.calls
    assert not copies.asked


def test_a_tree_without_a_kernel_is_a_refusal(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With no built library there is no sweep: the report says why, and the tool never ran."""
    gremlins = _lane(monkeypatch, tmp_path)
    lib = mutation_run.REPO_ROOT / "build" / "libaletheia-ffi.so"
    lib.unlink()
    copies = install_copies(monkeypatch, tmp_path / "copies")
    report = mutation_run.run_go(_artifacts(tmp_path))
    assert report.error == (
        f"libaletheia-ffi.so not found at {lib}; run `cabal run shake -- build` first"
    )
    assert not gremlins.calls
    assert not copies.asked


# The survivors, which the ledger names.


def test_the_survivor_rows_are_read_from_the_lane_s_report(tmp_path: Path) -> None:
    """The report the lane left gives each survivor's row; without one there is none to judge."""
    assert go_survivor_rows(tmp_path) is None
    text = json.dumps(spell_gremlins_report(_JUDGED))
    _ = (tmp_path / GO_REPORT).write_text(text, encoding="utf-8")
    assert go_survivor_rows(tmp_path) == {
        ("INVERT_LOGICAL", "go/aletheia/client.go", "if a && b {"): 1
    }


_RECORDED: Final[LedgerRow] = {
    "mutator": MutatorName("INVERT_LOGICAL"),
    "file": _CLIENT_PATH,
    "text": RowText("if a && b {"),
    "count": MutantCount(1),
}


def _another_survivor_recorded() -> Spec:
    """Stand in for the record with one Go survivor, on a line the planted tree does not have."""
    return {"bindings": {"go": {"baseline": {"survivors": 1, "survivors_ledger": [_RECORDED]}}}}


def test_a_survivor_traded_for_another_fails_the_lane(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """At an unchanged count, the lane's own run holds each survivor to the ledger."""
    gremlins = _lane(monkeypatch, tmp_path)
    gremlins.swept = "LIVED"
    _ = install_copies(monkeypatch, tmp_path / "copies")
    base = mutation_run.REPO_ROOT / "benchmarks"
    monkeypatch.setattr("sys.argv", ["mutation_run"])
    monkeypatch.setattr(mutation_run, "RUNNERS", [("go", "NO_SKIP", mutation_run.run_go)])
    monkeypatch.setattr(mutation_run, "bindings_in_scope", _every_binding)
    monkeypatch.setattr(mutation_run, "load_spec", _another_survivor_recorded)
    monkeypatch.setattr(mutation_run, "ARTIFACT_BASE", base)
    monkeypatch.setattr(mutation_run, "short_sha", _a_commit)
    assert mutation_run.main() == 1
    summary = json.loads((base / "abc1234" / "summary.json").read_text(encoding="utf-8"))
    assert table(summary, "drift", "go") == {
        "status": "regression",
        "observed_survivors": 1,
        "baseline_survivors": 1,
        "stale_ledger": [_RECORDED],
        "unrecorded_survivors": [
            {
                "mutator": "CONDITIONALS_NEGATION",
                "file": "go/aletheia/client.go",
                "text": "uncommitted edit",
                "count": 1,
            }
        ],
    }


def _every_binding(_repo_root: Path) -> None:
    """Stand in for the scope of a run that sweeps every binding."""


def _a_commit(_repo_root: Path) -> ShortSha:
    """Stand in for the commit a run records."""
    return ShortSha("abc1234")
