# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The Go mutation lane's shards: which files each sweeps, and the proof that they add up.

The Go sweep is cut across CI jobs by file, as the C++ sweep is cut into
slices: a shard runs gremlins under the package's own configuration with the
files of every other shard added to ``exclude-files``, so it sweeps its own
files' mutants alone, and the merge unions the shards back into the lane's
verdict.

The files are cut on their sizes, read from the tree, so nothing here is a
list anyone keeps and the cut waits on no run; a file's size stands for its
share of the sweep.

Each shard takes the package's census after its sweep, by a dry run under the
package's own configuration, and writes it beside its report with its own
files.  The merge holds the shards to that census, file by file: every shard
read the same census, the shards' files are disjoint and are the whole domain,
and each shard swept exactly the census's mutants of its own files and none of
anyone else's.  A shard whose configuration lost one of the package's own
exclusions sweeps mutants the census does not carry, and one that excluded too
much sweeps fewer than it does, so either refuses the merge; the C++ merge
compares its union with a recorded total instead, its census costing a whole
build.

Every figure is read from the JSON report each run writes
(``tools/mutation_go_report.py``); what gremlins prints is kept as the lane's
log, for a person.
"""

from __future__ import annotations

import collections
import json
import os
import re
import shutil
from pathlib import Path
from typing import TYPE_CHECKING, Literal, NamedTuple, NewType, TypedDict, cast

import yaml

from tools._common import (
    CommandWord,
    EnvName,
    EnvValue,
    RelPath,
    find_executable,
    git_ls_files,
    run_capture,
)
from tools._documents import DocumentShapeError, integer, table, texts
from tools.mutation_cpp_slices import MutantCounts, Slice, partition
from tools.mutation_go_report import (
    GO_PACKAGE,
    GoMutants,
    PackageFile,
    no_verdict,
    read_gremlins_report,
    spell_gremlins_report,
    survivor_rows,
)
from tools.mutation_report import (
    ArtifactName,
    MutantCount,
    MutationReport,
    Observed,
    load_spec,
    one_file,
)

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Iterable, Mapping, Sequence

    from tools._documents import Value
    from tools.mutation_report import SurvivorKey

# Shards the Go sweep is cut into.  Two, because two already put the lane below
# the other lanes' wall clock, and each further shard pays the job's setup again
# for less.
GO_SHARDS = 2

# The configuration file the lane names to gremlins, repository-relative.
GO_CONFIG = "go/.gremlins.yaml"

GO_STAGE_ENV = "ALETHEIA_MUTATION_GO_STAGE"
GO_SHARDS_ENV = "ALETHEIA_MUTATION_GO_SHARDS"

# What the stage reads as where the process merges the shards rather than sweeping.
GO_MERGE_STAGE = "merge"

# The merge stage's record of each shard's wall clock, beside ``go.json``.
GO_SHARDS_REPORT = "go-shards.json"

# One shard of the sweep, numbered from one.
ShardNumber = NewType("ShardNumber", int)

# The name a report carries for its binding, ``go`` or one shard's ``go-1``.
Binding = NewType("Binding", str)

# A regular expression gremlins matches against a ``PackageFile``.
FilePattern = NewType("FilePattern", str)

# What a gremlins run printed, which a person reads and the lane keeps.
GremlinsLog = NewType("GremlinsLog", str)

# A gremlins configuration file's text.
GremlinsConfigText = NewType("GremlinsConfigText", str)

# The log of a sweep of the whole package, or of the shards' sweeps merged.
GO_RAW_LOG = ArtifactName("go.raw.txt")

# The report of that sweep, or the shards' reports merged into one.
GO_REPORT = ArtifactName("go-gremlins.json")

# The report of the dry run a whole sweep takes its census by.
GO_CENSUS = ArtifactName("go-census.json")

# A run's wall clock in seconds, as the runner's summary records it.
WallSeconds = NewType("WallSeconds", float)

# A commit as the runner's summary records it, its short hash.
ShortSha = NewType("ShortSha", str)

# Each shard's wall clock, by the binding it reported as.
type ShardElapsed = dict[Binding, WallSeconds]


class _SummaryRun(TypedDict, total=False):
    binding: Binding


class _Summary(TypedDict, total=False):
    """The part of the runner's ``summary.json`` the merge reads."""

    commit: ShortSha
    runs: list[_SummaryRun]
    elapsed_s: dict[Binding, WallSeconds]


# The part of gremlins' configuration this module reads and writes; every
# other entry the file carries is kept as read.
_Unleash = TypedDict("_Unleash", {"exclude-files": list[FilePattern]}, total=False)


class _GremlinsConfig(TypedDict, total=False):
    unleash: _Unleash


class ShardJson(TypedDict):
    """What one shard writes beside its report, as JSON."""

    shard: ShardNumber
    domain: list[RelPath]
    files: list[RelPath]
    census: MutantCounts


def read_shard_json(document: Value) -> ShardJson:
    """Return the record a parsed shard's file holds, refusing one of another shape by its path."""
    census = table(document, "census")
    return {
        "shard": ShardNumber(integer(document, "shard")),
        "domain": [RelPath(path) for path in texts(document, "domain")],
        "files": [RelPath(path) for path in texts(document, "files")],
        "census": {
            RelPath(path): MutantCount(integer(document, "census", path)) for path in census
        },
    }


def shard_record_name(number: ShardNumber) -> ArtifactName:
    """Name the file a shard writes its record to, beside its report."""
    return ArtifactName(f"go-shard-{number}.json")


def shard_log_name(number: ShardNumber) -> ArtifactName:
    """Name the file a shard writes its sweep's log to."""
    return ArtifactName(f"{shard_binding(number)}.raw.txt")


def shard_report_name(number: ShardNumber) -> ArtifactName:
    """Name the report gremlins writes of a shard's sweep."""
    return ArtifactName(f"go-gremlins-{number}.json")


def shard_census_name(number: ShardNumber) -> ArtifactName:
    """Name the report gremlins writes of the dry run a shard takes its census by."""
    return ArtifactName(f"go-census-{number}.json")


def shard_binding(number: ShardNumber) -> Binding:
    """Name the binding a shard reports as, so its report never reads as the lane's ``go.json``."""
    return Binding(f"go-{number}")


def is_go_shard(binding: Binding) -> bool:
    """Whether a report's binding name is one shard of the Go lane."""
    name = binding.removeprefix("go-")
    return name != binding and name.isdigit() and 1 <= int(name) <= GO_SHARDS


def go_stage() -> ShardNumber | Literal["merge"] | None:
    """Read what this process does from the environment; unset is the whole lane.

    Raises ``ValueError`` naming the variable on a value that is no shard, so a
    misspelt one in a CI job fails that job rather than sweeping the package
    whole or sweeping nothing.
    """
    stage = os.environ.get(GO_STAGE_ENV, "")
    if not stage:
        return None
    if stage == GO_MERGE_STAGE:
        return GO_MERGE_STAGE
    if not stage.isdigit() or not 1 <= int(stage) <= GO_SHARDS:
        msg = f"{GO_STAGE_ENV}={stage!r} is not a shard of 1 to {GO_SHARDS} or {GO_MERGE_STAGE!r}"
        raise ValueError(msg)
    return ShardNumber(int(stage))


# What every variable gremlins reads a setting from begins with: the setting's key
# follows it, upper-cased, its dots and dashes as underscores.
GREMLINS_SETTING_PREFIX = "GREMLINS_"


def gremlins_command(
    gremlins: Path, tree: Path, report: Path, *flags: Literal["--dry-run"]
) -> list[CommandWord]:
    """Spell gremlins' run over the package in ``tree``, reading that tree's configuration alone.

    Without ``--config``, gremlins reads the first ``.gremlins`` file, bare or
    with an extension viper reads, in ``/etc/gremlins``,
    ``$XDG_CONFIG_HOME/gremlins/gremlins``, ``~/.gremlins``, the module root
    and the working directory, so one at home replaces the tree's whole.  A
    shard writes its configuration to the same path in its tree.  What the run
    finds is written to ``report``.
    """
    words = [
        *(str(gremlins), "unleash", "--config", str(tree / GO_CONFIG)),
        *("--output", str(report), *flags, "./aletheia"),
    ]
    return [CommandWord(word) for word in words]


# gremlins' module, and the command of it the lane runs.
GREMLINS_MODULE = "github.com/go-gremlins/gremlins"

# A release of gremlins, as the record pins it: no leading ``v``.
GremlinsVersion = NewType("GremlinsVersion", str)

# What ``go version -m`` prints of a binary, the module it was built from among it.
BuildInfo = NewType("BuildInfo", str)
_BUILT_FROM = re.compile(rf"^\s*mod\s+{re.escape(GREMLINS_MODULE)}\s+v(\S+)", re.MULTILINE)


def gremlins_version(info: BuildInfo) -> GremlinsVersion | None:
    """Read the release a gremlins binary was built from, or None where it is not one.

    Go records it in the binary.  gremlins' own ``--version`` prints ``dev``
    for a binary ``go install`` built, whatever its release.
    """
    match = _BUILT_FROM.search(info)
    return GremlinsVersion(match.group(1)) if match else None


def pinned_gremlins() -> GremlinsVersion | None:
    """Read the gremlins release the record pins, or None where it pins none."""
    version = load_spec().get("bindings", {}).get("go", {}).get("version")
    return None if version is None else GremlinsVersion(version)


def check_gremlins(pinned: GremlinsVersion | None) -> Path | Prose:
    """Return gremlins' path when it is installed at ``pinned``, else why it is not."""
    if pinned is None:
        return Prose("docs/MUTATION_BENCH.yaml pins no gremlins release")
    install = f"go install {GREMLINS_MODULE}/cmd/gremlins@v{pinned}"
    try:
        go = find_executable("go")
        gremlins = find_executable("gremlins")
    except RuntimeError as exc:
        return Prose(f"{exc}; gremlins is installed by `{install}`")
    info = run_capture([go, "version", "-m", gremlins])
    found = gremlins_version(BuildInfo(info.stdout))
    if found != pinned:
        return Prose(
            f"gremlins {found or 'of no release'} is installed where the record pins {pinned}: "
            + f"`{install}`"
        )
    return Path(gremlins)


def without_gremlins_settings(caller: Mapping[EnvName, EnvValue]) -> dict[EnvName, EnvValue]:
    """Return the caller's environment without a variable gremlins reads a setting from.

    gremlins reads such a variable ahead of its configuration file, so one
    left in the caller's shell turns a mutator off, or moves a time limit, in
    place of what the tree says.  The tests gremlins runs inherit the rest.
    """
    return {
        name: value
        for name, value in caller.items()
        if not name.startswith(GREMLINS_SETTING_PREFIX)
    }


def _config(config_path: Path) -> _GremlinsConfig:
    """Read gremlins' configuration as a mapping, refusing anything else with its path."""
    document = yaml.safe_load(config_path.read_text(encoding="utf-8"))
    if not isinstance(document, dict):
        msg = f"{config_path} is not a gremlins configuration: its top level is no mapping"
        raise TypeError(msg)
    return cast("_GremlinsConfig", document)


def held_out_patterns(config_path: Path) -> list[FilePattern]:
    """Read the file patterns the package's configuration holds out of every sweep."""
    excludes = _config(config_path).get("unleash", {}).get("exclude-files", [])
    return [FilePattern(str(pattern)) for pattern in excludes]


def hold_out_pattern(path: RelPath) -> FilePattern:
    """Build the gremlins pattern matching one file of the package and nothing else.

    gremlins matches ``exclude-files`` against a file's path relative to the
    package, so the pattern is anchored at the start of that path or at a
    separator, and at its end: ``enrich.go`` does not reach ``re_enrich.go``.
    """
    return FilePattern("(^|/)" + re.escape(_package_file(path)) + "$")


def _package_file(path: RelPath) -> PackageFile:
    return PackageFile(path.removeprefix(GO_PACKAGE + "/"))


def shard_domain(repo_root: Path, config_path: Path) -> list[RelPath]:
    """Every file a shard can claim: the package's sources, less what the configuration holds out.

    Derived from the tree rather than listed, so a file the package gains
    joins the partition the moment it is tracked; the configuration's patterns
    are matched the way gremlins matches them, against the path within the
    package.
    """
    holdouts = [re.compile(pattern) for pattern in held_out_patterns(config_path)]
    return sorted(
        path
        for path in git_ls_files(repo_root, GO_PACKAGE)
        if path.endswith(".go")
        and not path.endswith("_test.go")
        and "/" not in str(_package_file(path))
        and not any(holdout.search(_package_file(path)) for holdout in holdouts)
    )


def mutants_by_file(mutants: GoMutants) -> MutantCounts:
    """Count a report's mutants by file, whatever became of them."""
    return dict(collections.Counter(RelPath(f"{GO_PACKAGE}/{mutant.file}") for mutant in mutants))


def shard_files(repo_root: Path, domain: Sequence[RelPath], number: ShardNumber) -> Slice:
    """Cut one shard's files out of the domain, each weighing its size in the tree."""
    sizes = {path: (repo_root / path).stat().st_size for path in domain}
    return partition(domain, sizes, GO_SHARDS)[number - 1]


_GENERATED_HEADER = """\
# Generated by tools/mutation_go.py for shard {number} of {total} of the Go
# mutation lane: the package's own configuration, with the files of the other
# shards held out so this sweep carries this shard's mutants alone.
"""


def shard_config_text(
    config_path: Path, held_out: Iterable[RelPath], number: ShardNumber
) -> GremlinsConfigText:
    """Write one shard's gremlins configuration: the package's, the other shards' files held out.

    The mutators and the package's own exclusions stay as written.  The
    exclusions are extended rather than passed on the command line, because
    an ``--exclude-files`` there replaces the configuration's list instead of
    adding to it, which brings back the generated files the package holds out.
    """
    config = _config(config_path)
    unleash = config.setdefault("unleash", {})
    unleash["exclude-files"] = held_out_patterns(config_path) + [
        hold_out_pattern(path) for path in held_out
    ]
    header = _GENERATED_HEADER.format(number=number, total=GO_SHARDS)
    return GremlinsConfigText(header + yaml.safe_dump(config, sort_keys=False))


class ShardRecord(NamedTuple):
    """What a shard wrote beside its report: the census, its domain and its files."""

    number: ShardNumber
    domain: tuple[RelPath, ...]
    files: tuple[RelPath, ...]
    census: MutantCounts

    def to_json(self) -> ShardJson:
        """Spell the record as the JSON a shard writes."""
        return {
            "shard": self.number,
            "domain": list(self.domain),
            "files": list(self.files),
            "census": dict(self.census),
        }

    @classmethod
    def from_json(cls, document: ShardJson) -> ShardRecord:
        """Read a record a shard wrote."""
        return cls(
            ShardNumber(document["shard"]),
            tuple(RelPath(path) for path in document["domain"]),
            tuple(RelPath(path) for path in document["files"]),
            {RelPath(path): count for path, count in document["census"].items()},
        )


class ShardCut(NamedTuple):
    """One shard's part of the package, cut before its sweep, and the configuration to restore."""

    number: ShardNumber
    domain: tuple[RelPath, ...]
    files: Slice
    package_config: GremlinsConfigText


class ShardSweep(NamedTuple):
    """One shard's contribution to the merge: its record and the mutants it swept."""

    record: ShardRecord
    mutants: GoMutants


def merge_refusal(shards: Sequence[ShardSweep]) -> Prose | None:
    """Say why the shards' sweeps do not add up to the package's census, or None where they do.

    The shards must be every shard once, read one census over one domain,
    claim disjoint files that are the whole domain, and each must have swept
    exactly the census's mutants of its own files: a file it swept that it
    does not claim, or a count short of or over the census, is a sweep that
    did not do what its record says.
    """
    return _census_refusal(shards) or _claim_refusal(shards) or _sweep_refusal(shards)


def _census_refusal(shards: Sequence[ShardSweep]) -> Prose | None:
    """Refuse a set of shards that is not every shard once, or that read two censuses."""
    numbers = sorted(shard.record.number for shard in shards)
    if numbers != list(range(1, GO_SHARDS + 1)):
        return Prose(f"the Go shards present are {numbers}, wanted 1 to {GO_SHARDS} once each")
    first = shards[0].record
    for shard in shards[1:]:
        if shard.record.census != first.census or shard.record.domain != first.domain:
            return Prose(
                f"Go shards {first.number} and {shard.record.number} read different "
                + "censuses or domains: the tree or the tool differed between their runs"
            )
    outside = sorted(set(first.census) - set(first.domain))
    if outside:
        return Prose(f"the census names files outside the shards' domain: {', '.join(outside)}")
    return None


def _claim_refusal(shards: Sequence[ShardSweep]) -> Prose | None:
    """Refuse shards whose files overlap, or leave a file of the domain to nobody."""
    claimed: dict[RelPath, ShardNumber] = {}
    for shard in shards:
        for path in shard.record.files:
            if path in claimed:
                owner = claimed[path]
                return Prose(f"{path} is claimed by Go shards {owner} and {shard.record.number}")
            claimed[path] = shard.record.number
    unclaimed = sorted(set(shards[0].record.domain) - set(claimed))
    if unclaimed:
        return Prose(f"no Go shard claims {', '.join(unclaimed)}")
    return None


def _sweep_refusal(shards: Sequence[ShardSweep]) -> Prose | None:
    """Refuse a shard that swept other than the census's mutants of its own files."""
    census = shards[0].record.census
    for shard in shards:
        wanted = {path: census[path] for path in shard.record.files if census.get(path)}
        off = _off_census(shard.mutants, wanted)
        if off is not None:
            return Prose(f"Go shard {shard.record.number} did not sweep its census: {off}")
    return None


def _off_census(mutants: GoMutants, wanted: MutantCounts) -> Prose | None:
    """Name each file a sweep made another count of mutants in than ``wanted``, None without one."""
    swept = mutants_by_file(mutants)
    off = sorted(
        f"{path}: swept {swept.get(path, 0)}, census {wanted.get(path, 0)}"
        for path in set(swept) | set(wanted)
        if swept.get(path, 0) != wanted.get(path, 0)
    )
    return Prose("; ".join(off)) if off else None


def held_to_census(mutants: GoMutants | Prose, census: GoMutants) -> GoMutants | Prose:
    """Return a whole sweep's mutants, or why they are not those the census lists by file."""
    if not isinstance(mutants, tuple):
        return mutants
    off = _off_census(mutants, mutants_by_file(census))
    if off is None:
        return mutants
    return Prose(f"the sweep is off the census taken after it: {off}")


def shards_elapsed(shards_dir: Path, commit: ShortSha) -> ShardElapsed | Prose:
    """Read each shard's wall clock from the summary its run wrote, or say what is wrong.

    Every shard's summary must be there, once, and must record the commit the
    merge runs at: the shards of another commit merge into a verdict about
    nothing.
    """
    elapsed: ShardElapsed = {}
    for summary_path in sorted(shards_dir.rglob("summary.json")):
        summary = cast("_Summary", json.loads(summary_path.read_text(encoding="utf-8")))
        bindings = [run.get("binding", Binding("")) for run in summary.get("runs", [])]
        shards = [binding for binding in bindings if is_go_shard(binding)]
        secs = summary.get("elapsed_s", {}).get(Binding("go"))
        if not shards or secs is None:
            continue
        if summary.get("commit") != commit:
            return Prose(
                f"{summary_path} is a run at {summary.get('commit')}, the merge is at {commit}"
            )
        if shards[0] in elapsed:
            return Prose(f"{summary_path} is a second {shards[0]} shard")
        elapsed[shards[0]] = secs
    wanted = [shard_binding(ShardNumber(number)) for number in range(1, GO_SHARDS + 1)]
    missing = [shard for shard in wanted if shard not in elapsed]
    if missing:
        return Prose(f"no summary of the {', '.join(missing)} shard under {shards_dir}")
    return elapsed


# The binding the whole Go lane reports as, and the merge of its shards.
GO_LANE = Binding("go")


def go_refusal(
    binding: Binding, error: Prose, log: GremlinsLog = GremlinsLog("")
) -> MutationReport:
    """Report a Go run that reached no verdict, with why and what it printed meanwhile."""
    return MutationReport(binding, "gremlins", 0, 0, log, error=error)


def sweep_report(
    mutants: GoMutants | Prose, log: GremlinsLog, binding: Binding = GO_LANE
) -> MutationReport:
    """Report what a sweep's mutants come to, or why it gives no verdict.

    A sweep whose report cannot be read, one that made no mutant, and one with
    a mutant no figure of the record counts (``no_verdict``) give none.  A
    mutant that timed out is neither killed nor survived, whether its build or
    its tests used the time up, and one that was not covered or not viable is
    neither as well, so each is counted apart and ``generated`` is every
    mutant the sweep made.
    """
    if not isinstance(mutants, tuple):
        return go_refusal(binding, mutants, log)
    if not mutants:
        return go_refusal(binding, Prose("gremlins made no mutant"), log)
    refused = no_verdict(mutants)
    if refused is not None:
        return go_refusal(binding, refused, log)
    of = collections.Counter(mutant.status for mutant in mutants)
    return MutationReport(
        binding,
        "gremlins",
        of["KILLED"],
        of["LIVED"],
        log,
        observed=Observed(
            timeouts=of["TIMED OUT"] + of["RUN TIMED OUT"],
            generated=MutantCount(len(mutants)),
            not_covered=MutantCount(of["NOT COVERED"]),
            mutated_files=frozenset(mutants_by_file(mutants)),
        ),
    )


def go_survivor_rows(artifact_dir: Path) -> collections.Counter[SurvivorKey] | None:
    """Read the Go sweep's survivor rows from its report, if it left one that reads."""
    mutants = read_gremlins_report(artifact_dir / GO_REPORT)
    return survivor_rows(mutants) if isinstance(mutants, tuple) else None


def cut_go_shard(tree: Path, number: ShardNumber) -> ShardCut:
    """Cut one shard out of the package and write its configuration into the tree."""
    config = tree / GO_CONFIG
    package_config = GremlinsConfigText(config.read_text(encoding="utf-8"))
    domain = tuple(shard_domain(tree, config))
    files = shard_files(tree, domain, number)
    held_out = [path for path in domain if path not in files]
    _ = config.write_text(shard_config_text(config, held_out, number), encoding="utf-8")
    return ShardCut(number, domain, files, package_config)


def record_go_shard(cut: ShardCut, census: GoMutants, artifact_dir: Path) -> Prose:
    """Write a shard's record beside its report, and return the lines that open its log."""
    counts = mutants_by_file(census)
    record = ShardRecord(cut.number, cut.domain, cut.files, counts)
    _ = (artifact_dir / shard_record_name(cut.number)).write_text(
        json.dumps(record.to_json(), indent=2)
    )
    carried = sum(counts.get(path, 0) for path in cut.files)
    return Prose(
        f"=== Go shard {cut.number} of {GO_SHARDS}: {len(cut.files)} files, {carried} of "
        + f"{len(census)} mutants ===\n"
        + "".join(f"  {path}\n" for path in cut.files)
    )


def _read_go_shard(
    shards_dir: Path, artifact_dir: Path, number: ShardNumber
) -> tuple[ShardSweep, GremlinsLog] | Prose:
    """Copy a shard's record, report and log beside the merge and read them, or say what's wrong."""
    for name in (shard_record_name(number), shard_report_name(number), shard_log_name(number)):
        found = one_file(shards_dir, name)
        if not isinstance(found, Path):
            return found
        _ = shutil.copyfile(found, artifact_dir / name)
    mutants = read_gremlins_report(artifact_dir / shard_report_name(number))
    if not isinstance(mutants, tuple):
        return mutants
    record = (artifact_dir / shard_record_name(number)).read_text(encoding="utf-8")
    log = (artifact_dir / shard_log_name(number)).read_text(encoding="utf-8")
    try:
        document = read_shard_json(json.loads(record))
    except DocumentShapeError as refused:
        return Prose(f"{shard_record_name(number)}: {refused}")
    return ShardSweep(ShardRecord.from_json(document), mutants), GremlinsLog(log)


def merge_go_shards(artifact_dir: Path, commit: ShortSha) -> MutationReport:
    """Merge the shards' sweeps found under the directory ``GO_SHARDS_ENV`` names.

    Each shard's record, report and log are wanted exactly once under that
    directory, wherever the download put them, and the shards must add up to
    the census they took after their sweeps (``merge_refusal``): the merge
    holds them to no recorded total, the census being what the dry run
    measured.  The shards' mutants are written as one report where a whole
    sweep's would be, so the lane's verdict is read from either alike.
    """
    shards_env = os.environ.get(GO_SHARDS_ENV, "")
    if not shards_env:
        return go_refusal(
            GO_LANE,
            Prose(f"{GO_STAGE_ENV}={GO_MERGE_STAGE} reads the shards from {GO_SHARDS_ENV}: unset"),
        )
    shards_dir = Path(shards_env)
    raw = f"=== merge of the Go shards under {shards_dir} ===\n"
    sweeps: list[ShardSweep] = []
    logs: list[GremlinsLog] = []
    for number in (ShardNumber(n) for n in range(1, GO_SHARDS + 1)):
        read = _read_go_shard(shards_dir, artifact_dir, number)
        if not isinstance(read, tuple):
            return go_refusal(GO_LANE, read, GremlinsLog(raw + read + "\n"))
        sweeps.append(read[0])
        logs.append(read[1])
    refusal = merge_refusal(sweeps)
    if refusal is not None:
        return go_refusal(GO_LANE, refusal, GremlinsLog(raw + refusal + "\n"))
    elapsed = shards_elapsed(shards_dir, commit)
    if not isinstance(elapsed, dict):
        return go_refusal(GO_LANE, elapsed, GremlinsLog(raw + elapsed + "\n"))
    _ = (artifact_dir / GO_SHARDS_REPORT).write_text(json.dumps(elapsed, indent=2))
    mutants = tuple(mutant for sweep in sweeps for mutant in sweep.mutants)
    _ = (artifact_dir / GO_REPORT).write_text(
        json.dumps(spell_gremlins_report(mutants), indent=2), encoding="utf-8"
    )
    raw += "".join(f"{shard} swept in {secs}s\n" for shard, secs in elapsed.items())
    raw += "".join(logs)
    _ = (artifact_dir / GO_RAW_LOG).write_text(raw)
    return sweep_report(mutants, GremlinsLog(raw))
