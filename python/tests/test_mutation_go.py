# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The Go lane's shards cut the package on a census, and the merge holds them to it.

A shard sweeps the package under its own configuration with the other shards'
files held out; the merge refuses shards that do not add up to the census
they cut on, file by file.  Each refusal is staged here by a fixture that
breaks exactly the claim it holds, and the end-to-end merge is shown to give
the counts, the rows and the report a whole sweep of the same mutants gives.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING, Final, NamedTuple, NewType, TypedDict, cast

import pytest
import yaml
from _gremlins import GREMLINS, Gremlins, failed_census, install_gremlins, one_killed
from _planted_document import refusal_of
from _scratch_copies import install as install_copies

from tools import mutation_run
from tools._common import RelPath
from tools._documents import ItemPlace
from tools.mutation_go import (
    GO_CONFIG,
    GO_MERGE_STAGE,
    GO_RAW_LOG,
    GO_REPORT,
    GO_SHARDS,
    GO_SHARDS_ENV,
    GO_STAGE_ENV,
    Binding,
    FilePattern,
    GremlinsLog,
    ShardNumber,
    ShardRecord,
    ShardSweep,
    ShortSha,
    WallSeconds,
    go_stage,
    go_survivor_rows,
    hold_out_pattern,
    is_go_shard,
    merge_refusal,
    mutants_by_file,
    read_shard_json,
    shard_census_name,
    shard_config_text,
    shard_domain,
    shard_files,
    shard_log_name,
    shard_record_name,
    shard_report_name,
)
from tools.mutation_go_report import (
    GO_PACKAGE,
    GoMutant,
    GoMutants,
    GremlinsStatus,
    PackageFile,
    read_gremlins_report,
    spell_gremlins_report,
    survivor_rows,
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
    from collections.abc import Callable

    from _scratch_copies import ScratchCopies

    from tools._documents import Step
    from tools.mutation_cpp_slices import MutantCounts
    from tools.mutation_report import ArtifactName

    from aletheia.types import JSONValue

_REPO = Path(__file__).resolve().parents[2]

# What a CI job sets the stage variable to.
_StageText = NewType("_StageText", str)

# A mutator gremlins can switch on, by its configuration name.
_MutatorSwitch = NewType("_MutatorSwitch", str)


class _Mutator(TypedDict):
    enabled: bool


_Unleash = TypedDict("_Unleash", {"exclude-files": list[FilePattern]})


class _Config(TypedDict):
    """The gremlins configuration as the package's file spells it."""

    unleash: _Unleash
    mutants: dict[_MutatorSwitch, _Mutator]


def _mutant(file: PackageFile, line: LineNumber, status: GremlinsStatus) -> GoMutant:
    """Build a mutant of that file and line, whose source names both."""
    text = SourceLine(f"\tif {file}{line} {{")
    return GoMutant(file, line, MutatorName("CONDITIONALS_NEGATION"), status, text)


# The three files a.go, b.go and c.go as two shards sweep them, a.go and c.go
# in shard 1 and b.go in shard 2, and as a dry run lists them.
_SHARD_1: Final[GoMutants] = (
    _mutant(PackageFile("a.go"), LineNumber(1), "KILLED"),
    _mutant(PackageFile("a.go"), LineNumber(3), "LIVED"),
    _mutant(PackageFile("a.go"), LineNumber(5), "NOT COVERED"),
    _mutant(PackageFile("c.go"), LineNumber(2), "TIMED OUT"),
)
_SHARD_2: Final[GoMutants] = (
    _mutant(PackageFile("b.go"), LineNumber(7), "KILLED"),
    _mutant(PackageFile("b.go"), LineNumber(9), "KILLED"),
    _mutant(PackageFile("b.go"), LineNumber(11), "LIVED"),
)
_DRY: Final[GoMutants] = tuple(
    mutant._replace(status="RUNNABLE") for mutant in (*_SHARD_1, *_SHARD_2)
)


def _path(name: PackageFile) -> RelPath:
    return RelPath(f"go/aletheia/{name}")


_DOMAIN = (
    _path(PackageFile("a.go")),
    _path(PackageFile("b.go")),
    _path(PackageFile("c.go")),
    _path(PackageFile("empty.go")),
)
_CENSUS: MutantCounts = {
    _path(PackageFile("a.go")): 3,
    _path(PackageFile("b.go")): 3,
    _path(PackageFile("c.go")): 1,
}


def _sweeps(
    files_1: tuple[RelPath, ...] = (
        _path(PackageFile("a.go")),
        _path(PackageFile("c.go")),
        _path(PackageFile("empty.go")),
    ),
    files_2: tuple[RelPath, ...] = (_path(PackageFile("b.go")),),
    swept_2: GoMutants = _SHARD_2,
) -> list[ShardSweep]:
    return [
        ShardSweep(ShardRecord(ShardNumber(1), _DOMAIN, files_1, _CENSUS), _SHARD_1),
        ShardSweep(ShardRecord(ShardNumber(2), _DOMAIN, files_2, _CENSUS), swept_2),
    ]


def test_the_stage_is_a_shard_the_merge_or_unset(monkeypatch: pytest.MonkeyPatch) -> None:
    """Every shard and the merge read as themselves; nothing reads as the whole package."""
    monkeypatch.delenv(GO_STAGE_ENV, raising=False)
    assert go_stage() is None
    for number in range(1, GO_SHARDS + 1):
        monkeypatch.setenv(GO_STAGE_ENV, str(number))
        assert go_stage() == number
    monkeypatch.setenv(GO_STAGE_ENV, GO_MERGE_STAGE)
    assert go_stage() == GO_MERGE_STAGE


@pytest.mark.parametrize("value", ["0", str(GO_SHARDS + 1), "one", "-1", "merged"])
def test_a_stage_that_is_no_shard_is_refused_by_name(
    monkeypatch: pytest.MonkeyPatch, value: _StageText
) -> None:
    """A misspelt stage fails the job, naming the variable, rather than sweeping something else."""
    monkeypatch.setenv(GO_STAGE_ENV, value)
    with pytest.raises(ValueError, match=GO_STAGE_ENV):
        _ = go_stage()


def test_a_shard_binding_is_never_the_lane_s() -> None:
    """A shard reports as ``go-N``; the lane and other lanes' legs are no shard."""
    assert all(is_go_shard(Binding(f"go-{n}")) for n in range(1, GO_SHARDS + 1))
    for name in ("go", f"go-{GO_SHARDS + 1}", "go-0", "go-x", "cpp-1", "rust"):
        assert not is_go_shard(Binding(name)), name


def test_a_hold_out_pattern_matches_its_file_and_no_other() -> None:
    """Anchored at a separator and at the end, as gremlins reads a path within the package."""
    pattern = hold_out_pattern(_path(PackageFile("json.go")))
    compiled = re.compile(pattern)
    assert compiled.search("json.go")
    assert compiled.search("sub/json.go")
    for other in ("xjson.go", "re_json.go", "json.go.orig", "json_go"):
        assert not compiled.search(other), other


def test_a_shard_configuration_keeps_the_package_s_own_exclusions(tmp_path: Path) -> None:
    """The stringer outputs stay held out: a command-line exclude would have replaced them.

    The configuration's mutators stay as written too, and the other shards'
    files are added after the package's own patterns.
    """
    source = _REPO / GO_CONFIG
    text = shard_config_text(
        source, [_path(PackageFile("json.go")), _path(PackageFile("client.go"))], ShardNumber(1)
    )
    written = tmp_path / ".gremlins.yaml"
    _ = written.write_text(text, encoding="utf-8")
    shard = cast("_Config", yaml.safe_load(written.read_text(encoding="utf-8")))
    package = cast("_Config", yaml.safe_load(source.read_text(encoding="utf-8")))
    own = package["unleash"]["exclude-files"]
    assert own, "the package's configuration holds nothing out, so this test reads nothing"
    assert shard["unleash"]["exclude-files"] == [
        *own,
        hold_out_pattern(_path(PackageFile("json.go"))),
        hold_out_pattern(_path(PackageFile("client.go"))),
    ]
    assert shard["mutants"] == package["mutants"]


@pytest.mark.process("which files of the Go package the real tree tracks is git's own answer")
def test_the_domain_is_the_package_s_sources_less_tests_generated_files_and_testdata() -> None:
    """Every file a shard may claim, read from the tree and the configuration."""
    domain = shard_domain(_REPO, _REPO / GO_CONFIG)
    assert _path(PackageFile("json.go")) in domain
    assert not [path for path in domain if path.endswith("_test.go")]
    assert not [path for path in domain if path.endswith("_string.go")]
    assert not [path for path in domain if path.count("/") != 2]


def test_a_file_s_mutants_count_alike_whatever_became_of_them() -> None:
    """The census is what the dry run lists, by file; a sweep's counts are what it reported."""
    assert mutants_by_file(_DRY) == _CENSUS
    assert mutants_by_file(_SHARD_1) == {
        _path(PackageFile("a.go")): 3,
        _path(PackageFile("c.go")): 1,
    }
    assert mutants_by_file(_SHARD_2) == {_path(PackageFile("b.go")): 3}


def test_the_shards_partition_the_domain_on_the_files_sizes(tmp_path: Path) -> None:
    """Disjoint shards whose union is the domain, each file weighing its size in the tree.

    a.go, the heaviest, takes the first shard; b.go and c.go together weigh
    as much and take the second; the empty file goes to the first on the tie.
    """
    for path, size in zip(_DOMAIN, (300, 200, 100, 0), strict=True):
        target = tmp_path / path
        target.parent.mkdir(parents=True, exist_ok=True)
        _ = target.write_text("x" * size, encoding="utf-8")
    shards = [shard_files(tmp_path, _DOMAIN, ShardNumber(n)) for n in range(1, GO_SHARDS + 1)]
    assert shards == [
        (_path(PackageFile("a.go")), _path(PackageFile("empty.go"))),
        (_path(PackageFile("b.go")), _path(PackageFile("c.go"))),
    ]


def test_a_shard_record_reads_back_as_written() -> None:
    """The record a shard writes is the one the merge reads."""
    record = ShardRecord(ShardNumber(2), _DOMAIN, (_path(PackageFile("b.go")),), _CENSUS)
    document = json.loads(json.dumps(record.to_json()))
    assert read_shard_json(document) == document
    assert ShardRecord.from_json(read_shard_json(document)) == record


@pytest.mark.parametrize(
    ("path", "refusal"),
    [
        (("shard",), Prose("shard is not a whole number")),
        (("domain",), Prose("domain is not a list")),
        (("domain", ItemPlace(0)), Prose("domain.0 is not a string")),
        (("files",), Prose("files is not a list")),
        (("files", ItemPlace(0)), Prose("files.0 is not a string")),
        (("census",), Prose("census is not a mapping")),
        (("census", "go/a.go"), Prose("census.go/a.go is not a whole number")),
    ],
)
def test_a_shard_record_of_another_shape_is_refused_by_the_path(
    path: tuple[Step, ...], refusal: Prose
) -> None:
    """The reader holds every field to its kind, a list's items and the census's counts too."""
    record: JSONValue = {
        "shard": 1,
        "domain": ["go/a.go"],
        "files": ["go/a.go"],
        "census": {"go/a.go": 1},
    }
    assert refusal_of(read_shard_json, record, *path) == refusal


def test_shards_that_add_up_to_their_census_merge() -> None:
    """The fixture's two shards swept every census mutant once."""
    assert merge_refusal(_sweeps()) is None


def test_a_missing_or_repeated_shard_is_refused() -> None:
    """Every shard once: one alone, or one twice, is no lane."""
    sweeps = _sweeps()
    assert merge_refusal(sweeps[:1]) is not None
    assert merge_refusal([sweeps[0], sweeps[0]]) is not None


def test_shards_that_cut_on_different_censuses_are_refused() -> None:
    """A tree or a tool that differed between the shards' runs."""
    first, second = _sweeps()
    other = second.record._replace(census={**_CENSUS, _path(PackageFile("c.go")): 2})
    refusal = merge_refusal([first, ShardSweep(other, second.mutants)])
    assert refusal is not None
    assert "censuses" in refusal


def test_a_file_claimed_twice_or_by_nobody_is_refused() -> None:
    """The shards' files are disjoint and are the whole domain, the empty file included."""
    twice = merge_refusal(_sweeps(files_2=(_path(PackageFile("b.go")), _path(PackageFile("c.go")))))
    assert twice is not None
    assert "claimed by Go shards" in twice
    nobody = merge_refusal(
        _sweeps(files_1=(_path(PackageFile("a.go")), _path(PackageFile("c.go"))))
    )
    assert nobody is not None
    assert "no Go shard claims" in nobody
    assert "empty.go" in nobody


def test_a_census_file_outside_the_domain_is_refused() -> None:
    """A census naming a file no shard may claim is a domain read wrong."""
    first, second = _sweeps()
    census = {**_CENSUS, _path(PackageFile("x_string.go")): 4}
    records = [shard.record._replace(census=census) for shard in (first, second)]
    refusal = merge_refusal(
        [ShardSweep(records[0], first.mutants), ShardSweep(records[1], second.mutants)]
    )
    assert refusal is not None
    assert "outside the shards' domain" in refusal


def test_a_shard_short_of_its_census_is_refused() -> None:
    """A shard that excluded more than the other shards' files swept fewer mutants."""
    assert merge_refusal(_sweeps(swept_2=_SHARD_2[1:])) == (
        "Go shard 2 did not sweep its census: go/aletheia/b.go: swept 2, census 3"
    )


def test_a_shard_that_swept_a_file_it_does_not_claim_is_refused() -> None:
    """The command-line exclude trap: a shard that lost the package's own exclusions.

    Its sweep carries the generated file's mutants, which the census and its
    record do not, so the merge refuses it rather than counting them.
    """
    extra = _mutant(PackageFile("kind_string.go"), LineNumber(4), "KILLED")
    assert merge_refusal(_sweeps(swept_2=(*_SHARD_2, extra))) == (
        "Go shard 2 did not sweep its census: go/aletheia/kind_string.go: swept 1, census 0"
    )


def _log_of(number: ShardNumber) -> GremlinsLog:
    """Spell the log a shard of these tests left."""
    return GremlinsLog(f"what shard {number} printed\n")


def _write_shard(directory: Path, sweep: ShardSweep, commit: ShortSha, secs: WallSeconds) -> None:
    number = sweep.record.number
    shard_dir = directory / f"mutation-go-{number}" / commit
    shard_dir.mkdir(parents=True)
    _ = (shard_dir / shard_record_name(number)).write_text(json.dumps(sweep.record.to_json()))
    report = json.dumps(spell_gremlins_report(sweep.mutants))
    _ = (shard_dir / shard_report_name(number)).write_text(report)
    _ = (shard_dir / shard_log_name(number)).write_text(_log_of(number))
    summary = {"commit": commit, "elapsed_s": {"go": secs}, "runs": [{"binding": f"go-{number}"}]}
    _ = (shard_dir / "summary.json").write_text(json.dumps(summary))


# The commit every shard of these tests was swept at, and the merge runs at.
_SHA = ShortSha("abc1234")


@dataclass
class _FixedSha:
    """``short_sha`` as the lane resolves it: every repository's commit reads as ``_SHA``."""

    asked: list[Path | None] = field(default_factory=list[Path | None])

    def __call__(self, repo_root: Path | None = None) -> ShortSha:
        """Record the repository asked of and answer ``_SHA``."""
        self.asked.append(repo_root)
        return _SHA


def _fixed_sha(monkeypatch: pytest.MonkeyPatch) -> _FixedSha:
    sha = _FixedSha()
    monkeypatch.setattr(mutation_run, "short_sha", sha)
    return sha


def test_the_merge_gives_what_a_whole_sweep_of_the_same_mutants_gives(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Counts summed, every mutant line once, so the drift gate's rows are the whole sweep's."""
    shards_dir = tmp_path / "shards"
    sha = _fixed_sha(monkeypatch)
    for sweep, secs in zip(_sweeps(), (11.5, 12.25), strict=True):
        _write_shard(shards_dir, sweep, _SHA, WallSeconds(secs))
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    monkeypatch.setenv(GO_STAGE_ENV, GO_MERGE_STAGE)
    monkeypatch.setenv(GO_SHARDS_ENV, str(shards_dir))
    merged = mutation_run.run_go(artifacts)
    assert sha.asked == [mutation_run.REPO_ROOT]
    # Every shard's log follows the merge's own lines, in the shards' order.
    log = (
        f"=== merge of the Go shards under {shards_dir} ===\n"
        + "go-1 swept in 11.5s\ngo-2 swept in 12.25s\n"
        + "what shard 1 printed\nwhat shard 2 printed\n"
    )
    assert merged == MutationReport(
        "go",
        "gremlins",
        3,
        2,
        log,
        observed=Observed(
            timeouts=1,
            generated=MutantCount(7),
            not_covered=MutantCount(1),
            mutated_files=frozenset(mutants_by_file((*_SHARD_1, *_SHARD_2))),
        ),
    )
    whole = (*_SHARD_1, *_SHARD_2)
    assert read_gremlins_report(artifacts / GO_REPORT) == whole
    assert go_survivor_rows(artifacts) == survivor_rows(whole)
    assert (artifacts / GO_RAW_LOG).read_text(encoding="utf-8") == log
    assert json.loads((artifacts / "go-shards.json").read_text()) == {"go-1": 11.5, "go-2": 12.25}


def test_the_merge_refuses_shards_of_another_commit(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Shards swept at another commit say nothing about this one."""
    shards_dir = tmp_path / "shards"
    sha = _fixed_sha(monkeypatch)
    for sweep in _sweeps():
        _write_shard(shards_dir, sweep, ShortSha("0000000"), WallSeconds(1.0))
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    monkeypatch.setenv(GO_STAGE_ENV, GO_MERGE_STAGE)
    monkeypatch.setenv(GO_SHARDS_ENV, str(shards_dir))
    merged = mutation_run.run_go(artifacts)
    assert sha.asked == [mutation_run.REPO_ROOT]
    assert merged.error is not None
    assert "0000000" in merged.error
    assert f"the merge is at {_SHA}" in merged.error


@pytest.mark.parametrize("name_of", [shard_record_name, shard_report_name, shard_log_name])
def test_the_merge_refuses_a_shard_that_left_a_file_out(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    name_of: Callable[[ShardNumber], ArtifactName],
) -> None:
    """A shard its clock killed uploaded no report; the lane has no verdict without each file."""
    shards_dir = tmp_path / "shards"
    _ = _fixed_sha(monkeypatch)
    for sweep in _sweeps():
        _write_shard(shards_dir, sweep, _SHA, WallSeconds(1.0))
    name = name_of(ShardNumber(2))
    (shards_dir / "mutation-go-2" / _SHA / name).unlink()
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    monkeypatch.setenv(GO_STAGE_ENV, GO_MERGE_STAGE)
    monkeypatch.setenv(GO_SHARDS_ENV, str(shards_dir))
    said = f"0 copies of {name} under {shards_dir}, wanted one"
    log = f"=== merge of the Go shards under {shards_dir} ===\n{said}\n"
    assert mutation_run.run_go(artifacts) == MutationReport("go", "gremlins", 0, 0, log, error=said)


def test_the_merge_refuses_a_shard_whose_report_does_not_read(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The reader's own refusal, which names the shard's file, is the lane's."""
    shards_dir = tmp_path / "shards"
    _ = _fixed_sha(monkeypatch)
    for sweep in _sweeps():
        _write_shard(shards_dir, sweep, _SHA, WallSeconds(1.0))
    report = shards_dir / "mutation-go-1" / _SHA / shard_report_name(ShardNumber(1))
    _ = report.write_text('{"schema_version": 7}')
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    monkeypatch.setenv(GO_STAGE_ENV, GO_MERGE_STAGE)
    monkeypatch.setenv(GO_SHARDS_ENV, str(shards_dir))
    merged = mutation_run.run_go(artifacts)
    assert merged.error == "go-gremlins-1.json is of schema 7, and the lane reads 1"


def test_the_merge_refuses_a_shard_whose_record_does_not_read(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """A record of another shape is no shard to add up, and the refusal names its file."""
    shards_dir = tmp_path / "shards"
    _ = _fixed_sha(monkeypatch)
    for sweep in _sweeps():
        _write_shard(shards_dir, sweep, _SHA, WallSeconds(1.0))
    record = shards_dir / "mutation-go-2" / _SHA / shard_record_name(ShardNumber(2))
    _ = record.write_text('{"census": {}, "shard": 2, "domain": "go/a.go"}')
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    monkeypatch.setenv(GO_STAGE_ENV, GO_MERGE_STAGE)
    monkeypatch.setenv(GO_SHARDS_ENV, str(shards_dir))
    merged = mutation_run.run_go(artifacts)
    assert merged.error == "go-shard-2.json: domain is not a list"


def test_a_shard_is_a_leg_the_drift_gate_does_not_judge() -> None:
    """A shard's survivors are recorded; only the merge is held to the baseline."""
    shard = mutation_run.MutationReport("go-1", "gremlins", 10, 99, "")
    entry = mutation_run.drift_for(shard, {"go": {"baseline": {"survivors": 0}}})
    assert entry["status"] == "leg"


_PACKAGE = {"a.go": 300, "b.go": 200, "c.go": 100, "kind_string.go": 50, "a_test.go": 10}


def _sharded_repo(root: Path) -> Path:
    """Plant a tree whose Go package has three sources, a generated file and a test file."""
    package = root / "go" / "aletheia"
    package.mkdir(parents=True)
    for name, size in _PACKAGE.items():
        _ = (package / name).write_text("x" * size, encoding="utf-8")
    _ = (root / GO_CONFIG).write_text(
        "unleash:\n  exclude-files:\n    - '_string\\.go$'\nmutants:\n  invert-logical:\n"
        + "    enabled: true\n",
        encoding="utf-8",
    )
    (root / "build").mkdir()
    _ = (root / "build" / "libaletheia-ffi.so").write_bytes(b"")
    return root.resolve()


class _Listing(NamedTuple):
    """One ``git ls-files`` asked for: the repository and the pathspecs."""

    repo: Path
    patterns: tuple[RelPath, ...]


@dataclass
class _Listings:
    """``git ls-files`` over a planted tree, every file of which is tracked."""

    asked: list[_Listing] = field(default_factory=list[_Listing])

    def __call__(self, repo: Path, *patterns: RelPath) -> list[RelPath]:
        """Record the listing asked for and answer every file under its pathspecs."""
        self.asked.append(_Listing(repo, patterns))
        return sorted(
            RelPath(path.relative_to(repo).as_posix())
            for pattern in patterns
            for path in (repo / pattern).rglob("*")
            if path.is_file()
        )


@dataclass
class _Lane:
    """What the Go lane's sweep reaches outside itself, each standing in-process."""

    gremlins: Gremlins
    copies: ScratchCopies
    listings: _Listings


def _fake_lane(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> _Lane:
    lane = _Lane(
        install_gremlins(monkeypatch),
        install_copies(monkeypatch, tmp_path / "copies"),
        _Listings(),
    )
    monkeypatch.setattr("tools.mutation_go.git_ls_files", lane.listings)
    return lane


def _run_shard_1(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> tuple[MutationReport, Path]:
    """Run the lane as the first shard, and return its report and the directory it wrote to."""
    monkeypatch.setattr(mutation_run, "REPO_ROOT", _sharded_repo(tmp_path / "repo"))
    monkeypatch.setenv(GO_STAGE_ENV, "1")
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    return mutation_run.run_go(artifacts), artifacts


# What the first shard of the planted package writes above its sweep's log.
_SHARD_HEADER: Final = "=== Go shard 1 of 2: 1 files, 1 of 3 mutants ===\n  go/aletheia/a.go\n"


def test_a_shard_sweeps_its_files_then_takes_the_census_of_the_whole_package(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The sweep runs under the shard's configuration; the census is the package's own, whole."""
    lane = _fake_lane(tmp_path, monkeypatch)
    report, artifacts = _run_shard_1(tmp_path, monkeypatch)
    number = ShardNumber(1)
    log = Prose(_SHARD_HEADER + "sweep of a.go\n")
    assert report == one_killed(Binding("go-1"), log, RelPath("go/aletheia/a.go"))
    assert (artifacts / shard_log_name(number)).read_text(encoding="utf-8") == log
    sweep, dry = lane.gremlins.calls
    assert list(sweep.sources) == ["a.go"]
    assert list(dry.sources) == ["a.go", "b.go", "c.go"]
    record = read_shard_json(json.loads((artifacts / shard_record_name(number)).read_text()))
    assert record["files"] == ["go/aletheia/a.go"]
    assert record["census"] == {"go/aletheia/a.go": 1, "go/aletheia/b.go": 1, "go/aletheia/c.go": 1}
    assert lane.copies.asked == [mutation_run.REPO_ROOT]
    (copy,) = lane.copies.made
    command = [str(GREMLINS), "unleash", "--config", str(copy / GO_CONFIG), "--output"]
    assert sweep.words == [*command, str(artifacts / shard_report_name(number)), "./aletheia"]
    assert dry.words == [
        *(*command, str(artifacts / shard_census_name(number)), "--dry-run", "./aletheia"),
    ]
    assert [call.cwd for call in (sweep, dry)] == [copy / "go", copy / "go"]
    assert dry.env == sweep.env
    assert lane.listings.asked == [_Listing(copy, (RelPath(GO_PACKAGE),))]
    assert not copy.exists()


def test_a_shard_without_a_census_is_refused_with_its_log_kept(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A dry run that ended in an error leaves nothing to hold the shards to."""
    lane = _fake_lane(tmp_path, monkeypatch)
    lane.gremlins.failing = "dry run"
    report, artifacts = _run_shard_1(tmp_path, monkeypatch)
    log = Prose("sweep of a.go\n")
    assert report == failed_census(Binding("go-1"), log, Prose("a.go, b.go, c.go"))
    assert (artifacts / shard_log_name(ShardNumber(1))).read_text(encoding="utf-8") == log


def test_a_shard_whose_sweep_failed_takes_no_census(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The sweep's own error is the shard's, and no dry run follows it."""
    lane = _fake_lane(tmp_path, monkeypatch)
    lane.gremlins.failing = "sweep"
    report, _artifacts = _run_shard_1(tmp_path, monkeypatch)
    assert (report.binding, report.error) == ("go-1", "gremlins ended at exit 1")
    assert [call.dry for call in lane.gremlins.calls] == [False]


def test_two_stub_shards_merge_into_the_whole_package_s_verdict(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Each shard swept through the runner, then merged through it, as the lane runs them."""
    repo = _sharded_repo(tmp_path / "repo")
    lane = _fake_lane(tmp_path, monkeypatch)
    sha = _fixed_sha(monkeypatch)
    monkeypatch.setattr(mutation_run, "REPO_ROOT", repo)
    shards_dir = tmp_path / "shards"
    commit_sha = _SHA
    for number in range(1, GO_SHARDS + 1):
        monkeypatch.setenv(GO_STAGE_ENV, str(number))
        artifacts = shards_dir / f"mutation-go-{number}" / commit_sha
        artifacts.mkdir(parents=True)
        report = mutation_run.run_go(artifacts)
        assert report.error is None
        assert not [copy for copy in lane.copies.made if copy.exists()]
        summary = {"commit": commit_sha, "elapsed_s": {"go": 1.0}, "runs": [report.to_dict()]}
        _ = (artifacts / "summary.json").write_text(json.dumps(summary))
    merge_dir = tmp_path / "merge"
    merge_dir.mkdir()
    monkeypatch.setenv(GO_STAGE_ENV, GO_MERGE_STAGE)
    monkeypatch.setenv(GO_SHARDS_ENV, str(shards_dir))
    merged = mutation_run.run_go(merge_dir)
    assert merged.error is None
    assert (merged.killed, merged.survived) == (3, 0)
    assert sha.asked == [repo]
    assert lane.copies.asked == [repo] * GO_SHARDS
    assert lane.listings.asked == [
        _Listing(copy, (RelPath(GO_PACKAGE),)) for copy in lane.copies.made
    ]
