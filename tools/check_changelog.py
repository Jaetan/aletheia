# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""tools/check_changelog.py: Hold the CHANGELOG to its shape and to what a branch's files owe it.

The changelog has one entry per significant change and none for internal work
(AGENTS.md § Universal Rules).  Whether a change owes one is read from the pull
request's title, the subject its squash commit lands with, which
``tools/check_pr_title.py`` holds to the closed vocabulary of
``tools/commit_subjects.py``, to the files the branch changes and to the entry
it owes.  This gate refuses no commit subject: a commit on the branch reads in
the vocabulary only to mark the release preparation or a correction.  Comparing
the branch with the merge-base of a comparison ref (default ``main``), it holds
these:

* a branch that changes a record of the public surface (``SURFACE_RECORDS``:
  the feature matrix, which the parity tests hold every binding's listed
  symbols to; the C ABI's export snapshot; the wire codes and the log events,
  names consumers match on; the C++ layout record, which every program linked
  against the shared library is rebuilt for) edits ``CHANGELOG.md``;
* a branch whose commits correct the changelog (that module's ``corrected``)
  adds it no entry (``gained_entries``): against the merge-base, no section a
  top-level ``##`` heading opens holds more top-level list items than it did;
* the changelog names none of the project's probes (``probe_mentions``): a
  probe is an investigation's instrument, never what users get, so an entry
  states its change and the gate or test that holds it;
* an entry under ``## [Unreleased]`` is a bold lead and one line, two at most
  (``overlong_entries``): at most three source lines of at most 80 columns, opening
  with the lead; a released section is left as it was written;
* the ``## [Unreleased]`` section carries each of its ``###`` category headers
  once, and every one is a Keep-a-Changelog category: a second
  ``### Changed`` is where an entry lands out of sight of the first;
* a branch whose commits prepare a release (that module's ``released``) carries
  its cut from the merge-base, as ``docs/development/RELEASE.md`` makes it
  (``cut_problem``): the base's ``## [Unreleased]`` lines, in their order, under
  ``## [X.Y.Z] — YYYY-MM-DD`` for that version and a calendar date, below an empty
  ``## [Unreleased]``, no other line changed, and the version newer than every
  release the base holds; a branch preparing two versions is refused.

A local run cannot see whether the title owes an entry, nor refuse an edit
nothing owes: only the ``PR title`` workflow, ``.github/workflows/pr-title.yml``,
reads the title and holds that.  This gate is the Shake phony
``check-changelog``, which ``tools/run_ci.py`` runs.

Exit codes:
  0: a changed surface record has its CHANGELOG edit, a correction adds no
     entry, the section is sound, and a release the branch prepares is cut.
  1: a branch that changes a surface record and leaves ``CHANGELOG.md`` alone,
     a correction that adds an entry, an entry under ``## [Unreleased]`` over the
     size, a probe the changelog names, no ``## [Unreleased]`` section, a category
     header repeated under it, a header there that is not a category, a release the
     CHANGELOG does not cut from its base, or two releases.
  2: git cannot answer (no comparison ref, no merge-base, no top level), or
     ``CHANGELOG.md`` cannot be read as UTF-8, or, on a branch preparing a
     release or correcting the changelog, the merge-base's ``CHANGELOG.md``
     cannot.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from datetime import date
from enum import StrEnum
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple, NewType

from tools._common import RelPath, emit, find_executable
from tools._markdown import blocks, headings, sections
from tools._markdown import lines as commonmark_lines
from tools.commit_subjects import (
    VERSION_PATTERN,
    Branch,
    ReleaseVersion,
    Revision,
    corrected,
    read_branch,
    released,
    toplevel,
)

from aletheia.common_types import ExitStatus, PositiveInt, Prose

if TYPE_CHECKING:
    from tools._markdown import Section

DESCRIPTION = (
    "Require the CHANGELOG entry a changed public-surface record owes, hold a correction to "
    + "adding none, refuse a probe the CHANGELOG names, hold [Unreleased] to one header per "
    + "category and its entries to their size, and hold a release preparation to its cut."
)
TOOL = Prose("check-changelog")

COULD_NOT_CHECK = ExitStatus(2)

# The records of the public surface, each moved by a change a consumer sees.
SURFACE_RECORDS = frozenset(
    {
        RelPath("docs/FEATURE_MATRIX.yaml"),
        RelPath("haskell-shim/ffi-exports.snapshot"),
        RelPath("docs/WIRE_CODES.yaml"),
        RelPath("docs/LOG_EVENTS.yaml"),
        RelPath("docs/CPP_LAYOUT.yaml"),
    }
)
CHANGELOG = RelPath("CHANGELOG.md")

# The level of a category header under a release, ``###``, and of a release's own.
_CATEGORY_LEVEL = 3
_RELEASE_LEVEL = 2
UNRELEASED_HEADER = "## [Unreleased]"
# A release's heading as docs/development/RELEASE.md writes it: the version in
# brackets, an em dash, and the date of the cut.
_RELEASE_HEADING = re.compile(
    rf"\[(?P<version>{VERSION_PATTERN})\] — (?P<date>[0-9]{{4}}-[0-9]{{2}}-[0-9]{{2}})"
)
# What opens any release's heading, however the rest of it reads.
_RELEASE_OPENING = re.compile(rf"\[(?P<version>{VERSION_PATTERN})\]")
# A blank line as CommonMark reads one: spaces and tabs at most.
_BLANK = " \t"
# One of a version's three numbers.
VersionNumber = NewType("VersionNumber", int)
# How many entries a release section holds.
EntryCount = NewType("EntryCount", int)
# An entry is a list item at the top level, inside no quote and no other item.
_ENTRY_WITHIN = ("list",)
# An entry's size: a bold lead and one line, two at most, the width its lines are kept to.
_ENTRY_LINES = 3
_ENTRY_COLUMNS = 80
# An entry's opening, a list marker and the bold lead.
_BOLD_LEAD = re.compile(r"[-*+] \*\*\S")
# The word for the project's probes, in any form.
_PROBE_WORD = re.compile(r"prob(?:e|ing)", re.IGNORECASE)
# The other senses the changelog describes, each as written, wrapped anywhere: a
# mechanism of shipped code or of a gate that is called a probe.
_OTHER_SENSES = tuple(
    re.compile(sense)
    for sense in (
        # The build-staleness gate edits a runtime module, then reverts it.
        r"build-staleness\s+probes",
        r"edit/revert\s+probes",
        r"post-probe\s+build-ids",
        r"consecutive\s+probe\s+cycles",
        r"an\s+edit\s+probe\s+and\s+its\s+revert",
        r"now\s+probes\s+\*\*two\*\*",
        r"distinct\s+probe\s+tokens",
        r"killed\s+mid-probe",
        # A C++ table looked up with an empty key.
        r'a\s+`""`\s+probe',
        # The Go binding's size check on a serialised DBC.
        r"size\s+probe",
        r"\*is\*\s+the\s+probe",
        # The C++ renderer's search for the shared library.
        r"cwd-relative\s+probe",
    )
)


class Category(StrEnum):
    """The six Keep-a-Changelog categories, the only words a ``###`` header may carry."""

    ADDED = "Added"
    CHANGED = "Changed"
    DEPRECATED = "Deprecated"
    REMOVED = "Removed"
    FIXED = "Fixed"
    SECURITY = "Security"


class UnreleasedHeaders(NamedTuple):
    """What the ``## [Unreleased]`` section's ``###`` headers say about themselves.

    ``repeated`` names each category that heads two blocks, once, in the order
    its second block appears; ``unknown`` is every header that is not a category,
    as it reads; ``missing`` is whether the changelog has no ``## [Unreleased]``
    section at all.  Both lists empty and a section found is what the gate wants.
    """

    repeated: list[Category]
    unknown: list[str]
    missing: bool = False


def unreleased_headers(changelog: str) -> UnreleasedHeaders:
    """Audit the ``###`` headers under ``## [Unreleased]``.

    The changelog is read as CommonMark (``tools._markdown``): each section a
    top-level ``## [Unreleased]`` opens runs to the next top-level heading of level
    two or shallower, every such section is read, and a header is a top-level
    level-three heading inside one, whose category is the whole of what it
    renders, trimmed.  A heading-shaped line in code is neither.
    """
    seen: set[Category] = set()
    repeated: list[Category] = []
    unknown: list[str] = []
    text = Prose(changelog)
    unreleased = sections(text, Prose(UNRELEASED_HEADER))
    if not unreleased:
        return UnreleasedHeaders(repeated, unknown, missing=True)
    for heading in headings(text):
        if heading.level != _CATEGORY_LEVEL or heading.nested:
            continue
        if not any(found.first <= heading.line < found.end for found in unreleased):
            continue
        word = heading.text.strip()
        try:
            category = Category(word)
        except ValueError:
            unknown.append(word)
            continue
        if category in seen and category not in repeated:
            repeated.append(category)
        seen.add(category)
    return UnreleasedHeaders(repeated, unknown)


def owed(branch: Branch) -> list[RelPath]:
    """Give the public-surface records the branch changed, each owing an entry, in git's order."""
    return [path for path in branch.changed if path in SURFACE_RECORDS]


def read_text(path: Path) -> Prose | None:
    """Read a file the gate needs as UTF-8, or write why it cannot and give None."""
    try:
        return Prose(str(path.read_bytes(), "utf-8"))
    except (OSError, UnicodeDecodeError) as exc:
        _ = sys.stderr.write(f"check-changelog: FAIL — {path} cannot be read: {exc}\n")
        return None


def headers_refused(headers: UnreleasedHeaders) -> bool:
    """Write the refusal for a missing section or a repeated or unknown header; say if one was."""
    if headers.missing:
        _ = sys.stderr.write(
            f"check-changelog: FAIL — CHANGELOG.md has no '{UNRELEASED_HEADER}' section.\n"
        )
        return True
    if headers.repeated:
        named = ", ".join(f"### {category}" for category in headers.repeated)
        _ = sys.stderr.write(
            "check-changelog: FAIL — a category header appears more than once under "
            + f"'{UNRELEASED_HEADER}': {named}.\nMerge its entries under the first header.\n"
        )
        return True
    if headers.unknown:
        named = ", ".join(f"### {word}" for word in headers.unknown)
        allowed = ", ".join(category.value for category in Category)
        _ = sys.stderr.write(
            f"check-changelog: FAIL — a header under '{UNRELEASED_HEADER}' is not a "
            + f"Keep-a-Changelog category: {named}.\nThe categories are {allowed}.\n"
        )
        return True
    return False


def entry_refused(branch: Branch) -> bool:
    """Write the refusal for a branch whose surface records owe an entry it lacks; say if so."""
    records = owed(branch)
    if not records or CHANGELOG in branch.changed:
        return False
    lines = [
        "check-changelog: FAIL — the branch owes CHANGELOG.md an entry and leaves it alone.",
        *(f"  changes the public-surface record {path}" for path in records),
        "Add one entry under '## [Unreleased]': a bold lead and one line, two at most,",
        "however intricate the change; the detail belongs to the commit message.",
    ]
    _ = sys.stderr.write("\n".join(lines) + "\n")
    return True


class Gain(NamedTuple):
    """A release section holding more entries than it did at the merge-base."""

    section: Prose
    before: EntryCount
    after: EntryCount


class Mention(NamedTuple):
    """A line of the changelog naming the project's probes: its number and its text."""

    line: PositiveInt
    text: Prose


def entry_counts(changelog: Prose) -> dict[Prose, EntryCount]:
    """Count the entries under each release heading, keyed by the heading as written.

    A release heading is a top-level ``##`` heading, outside every quote and list;
    an entry is a top-level list item (``_ENTRY_WITHIN``) after it and before the
    next, read as CommonMark (``tools._markdown``).  Entries above the first
    release heading count under the empty key.
    """
    opened = [
        heading
        for heading in headings(changelog)
        if heading.level == _RELEASE_LEVEL and not heading.nested
    ]
    counts: dict[Prose, EntryCount] = {}
    for block in blocks(changelog):
        if block.kind != "item" or block.within != _ENTRY_WITHIN:
            continue
        above = [heading.source for heading in opened if heading.line < block.first]
        key = above[-1] if above else Prose("")
        counts[key] = EntryCount(counts.get(key, 0) + 1)
    return counts


def gained_entries(changelog: Prose, base: Prose) -> list[Gain]:
    """Give each release section holding more entries than at ``base``, in the changelog's order.

    A section ``base`` lacks held none there.  Counting is what holds a correction
    to adding nothing: an entry split in two counts as one added, a rewording or a
    rewrap as none.
    """
    before = entry_counts(base)
    return [
        Gain(section, EntryCount(before.get(section, 0)), after)
        for section, after in entry_counts(changelog).items()
        if after > before.get(section, 0)
    ]


def correction_refused(changelog: Prose, base: Prose) -> bool:
    """Write the refusal for a correction that adds an entry; say if it did."""
    gains = gained_entries(changelog, base)
    if not gains:
        return False
    lines = [
        "check-changelog: FAIL: the branch corrects CHANGELOG.md, and a section holds more "
        + "entries than at the merge-base:",
        *(
            f"  '## {gain.section}' {gain.before} to {gain.after}"
            if gain.section
            else f"  above the first release {gain.before} to {gain.after}"
            for gain in gains
        ),
        "A correction removes or rewrites entries and adds none; an entry belongs to the",
        "change that owes it, on a branch of its own.",
    ]
    _ = sys.stderr.write("\n".join(lines) + "\n")
    return True


class Overlong(NamedTuple):
    """An unreleased entry over its size: the line it opens on, and each way it is."""

    line: PositiveInt
    reasons: tuple[Prose, ...]


def overlong_entries(changelog: Prose) -> list[Overlong]:
    """Give each entry under ``[Unreleased]`` that is more than a bold lead and two lines.

    An entry is a top-level list item (``_ENTRY_WITHIN``) of a section headed
    ``## [Unreleased]``, its nested list included; read as CommonMark, so a wrapped
    line counts as the source writes it.  A released section is as it was written.
    """
    lines = commonmark_lines(changelog)
    unreleased = sections(changelog, Prose(UNRELEASED_HEADER))
    found: list[Overlong] = []
    for block in blocks(changelog):
        if block.kind != "item" or block.within != _ENTRY_WITHIN:
            continue
        if not any(section.first <= block.first < section.end for section in unreleased):
            continue
        source = list(lines[block.first - 1 : block.last])
        while not source[-1].strip(_BLANK):
            _ = source.pop()
        reasons: list[Prose] = []
        if len(source) > _ENTRY_LINES:
            reasons.append(Prose(f"{len(source)} lines, {_ENTRY_LINES} allowed"))
        widest = max(len(line) for line in source)
        if widest > _ENTRY_COLUMNS:
            reasons.append(Prose(f"a line of {widest} columns, {_ENTRY_COLUMNS} allowed"))
        if _BOLD_LEAD.match(source[0]) is None:
            reasons.append(Prose("no bold lead"))
        if reasons:
            found.append(Overlong(block.first, tuple(reasons)))
    return found


def overlong_refused(changelog: Prose) -> bool:
    """Write the refusal for an entry over its size; say if there was one."""
    over = overlong_entries(changelog)
    if not over:
        return False
    lines = [
        f"check-changelog: FAIL: an entry under '{UNRELEASED_HEADER}' is over its size:",
        *(f"  line {entry.line}: {', '.join(entry.reasons)}" for entry in over),
        "An entry is a bold lead and one line, two at most; the detail lives in the commit",
        "message.",
    ]
    _ = sys.stderr.write("\n".join(lines) + "\n")
    return True


def probe_mentions(changelog: Prose) -> list[Mention]:
    """Give each line naming the project's probes, once per line, in the changelog's order.

    The word is ``_PROBE_WORD`` in any case, a path such as ``probes/`` included; a
    match inside one of ``_OTHER_SENSES``, a mechanism an entry describes that is
    called a probe, is not the project's.  Lines are numbered as the file's
    newlines end them.
    """
    kept = [
        range(found.start(), found.end())
        for sense in _OTHER_SENSES
        for found in sense.finditer(changelog)
    ]
    written = changelog.split("\n")
    numbers: list[PositiveInt] = []
    for found in _PROBE_WORD.finditer(changelog):
        if any(found.start() in span for span in kept):
            continue
        number: PositiveInt = changelog.count("\n", 0, found.start()) + 1
        if number not in numbers:
            numbers.append(number)
    return [Mention(number, Prose(written[number - 1])) for number in numbers]


def probes_refused(changelog: Prose) -> bool:
    """Write the refusal for each line naming the project's probes; say if one did."""
    mentions = probe_mentions(changelog)
    if not mentions:
        return False
    lines = [
        "check-changelog: FAIL: CHANGELOG.md names the project's probes, which are internal:",
        *(f"  line {mention.line}: {mention.text.strip()}" for mention in mentions),
        "An entry states its change and the gate or test that holds it; the probe that showed",
        "it belongs to the commit message.",
    ]
    _ = sys.stderr.write("\n".join(lines) + "\n")
    return True


class VersionKey(NamedTuple):
    """A version as SemVer orders it: by major, then minor, then patch."""

    major: VersionNumber
    minor: VersionNumber
    patch: VersionNumber


class CutProblem(NamedTuple):
    """How a CHANGELOG falls short of a release's cut, and what fixes it."""

    found: Prose
    fix: Prose


class _Cut(NamedTuple):
    """The fresh ``## [Unreleased]`` section and the release section under it."""

    unreleased: Section
    release: Section


def _cut_fix(version: ReleaseVersion) -> Prose:
    """Say how docs/development/RELEASE.md cuts ``version``."""
    return Prose(
        "Cut it as docs/development/RELEASE.md says: the entries move under "
        + f"'## [{version}] — YYYY-MM-DD', below an empty '{UNRELEASED_HEADER}', and nothing "
        + "else changes."
    )


def _key(version: ReleaseVersion) -> VersionKey:
    """Order versions as SemVer does, number by number."""
    major, minor, patch = (VersionNumber(int(number)) for number in version.split("."))
    return VersionKey(major, minor, patch)


def _releases(text: Prose) -> list[ReleaseVersion]:
    """Return the version every top-level release heading of the text opens with."""
    found: list[ReleaseVersion] = []
    for heading in headings(text):
        matched = _RELEASE_OPENING.match(heading.source)
        if heading.level == _RELEASE_LEVEL and not heading.nested and matched is not None:
            found.append(ReleaseVersion(matched["version"]))
    return found


def _cut_shape(changelog: Prose, version: ReleaseVersion) -> _Cut | Prose:
    """Find the fresh section and the release under it, or say how the shape differs."""
    unreleased = sections(changelog, Prose(UNRELEASED_HEADER))
    if len(unreleased) != 1:
        return Prose(f"has {len(unreleased)} '{UNRELEASED_HEADER}' sections, not one")
    section = unreleased[0]
    if any(
        line.strip(_BLANK)
        for line in commonmark_lines(changelog)[section.first - 1 : section.end - 1]
    ):
        return Prose(f"is not empty under '{UNRELEASED_HEADER}'")
    wanted = f"'## [{version}] — YYYY-MM-DD'"
    following = [
        heading
        for heading in headings(changelog)
        if heading.line == section.end and heading.level == _RELEASE_LEVEL
    ]
    if not following:
        return Prose(f"has no {wanted} heading after '{UNRELEASED_HEADER}'")
    written = following[0].source
    matched = _RELEASE_HEADING.fullmatch(written)
    if matched is None or matched["version"] != version:
        return Prose(f"heads the section after '{UNRELEASED_HEADER}' {written!r}, not {wanted}")
    try:
        _ = date.fromisoformat(matched["date"])
    except ValueError:
        return Prose(f"dates release {version} {matched['date']!r}, which is not a calendar date")
    release = [
        found
        for found in sections(changelog, Prose(f"## {written}"))
        if found.heading.line == section.end
    ]
    return _Cut(section, release[0])


def cut_problem(changelog: Prose, base: Prose, version: ReleaseVersion) -> CutProblem | None:
    """Say how the CHANGELOG falls short of cutting ``version`` from ``base``, or None.

    The cut is docs/development/RELEASE.md's: the base's one ``## [Unreleased]``
    section renamed ``## [X.Y.Z] — YYYY-MM-DD``, for the version and a calendar
    date, under a fresh ``## [Unreleased]`` whose lines hold only spaces and tabs.
    Against the base, the release section holds the lines its ``[Unreleased]``
    held, blank ones included, in their order; the lines above the fresh section and
    below the release's are the base's own; and the version is newer than every
    release heading the base opens with ``[X.Y.Z]``.  Lines are read as CommonMark
    ends them, their terminators aside.  The date is read, never compared with
    today.
    """
    cut = _cut_shape(changelog, version)
    if not isinstance(cut, _Cut):
        return CutProblem(cut, _cut_fix(version))
    before = sections(base, Prose(UNRELEASED_HEADER))
    if len(before) != 1:
        return CutProblem(
            Prose(f"is cut from a base with {len(before)} '{UNRELEASED_HEADER}' sections, not one"),
            Prose(f"Merge the base's '{UNRELEASED_HEADER}' sections into one on main first."),
        )
    newest = max(_releases(base), key=_key, default=None)
    if newest is not None and _key(version) <= _key(newest):
        return CutProblem(
            Prose(f"names release {version}, not newer than the base's newest release, {newest}"),
            Prose(
                f"Prepare a version newer than {newest}, in the commit, the title and the heading."
            ),
        )
    moved = _moved(changelog, base, cut, before[0], version)
    return None if moved is None else CutProblem(moved, _cut_fix(version))


def _moved(
    changelog: Prose, base: Prose, cut: _Cut, held: Section, version: ReleaseVersion
) -> Prose | None:
    """Say how the cut moved other lines than the base's unreleased ones, or None.

    Lines are read as CommonMark ends them, their terminators aside.
    """
    head, before = commonmark_lines(changelog), commonmark_lines(base)
    moved = head[cut.release.first - 1 : cut.release.end - 1]
    if moved != before[held.first - 1 : held.end - 1]:
        return Prose(
            f"holds under release {version} other lines, or the same in another order, than "
            + f"the base's '{UNRELEASED_HEADER}' held"
        )
    above, below = head[: cut.unreleased.heading.line - 1], head[cut.release.end - 1 :]
    if above != before[: held.heading.line - 1] or below != before[held.end - 1 :]:
        return Prose(f"changes text outside '{UNRELEASED_HEADER}' and the new release's section")
    return None


def base_changelog(branch: Branch) -> Prose | None:
    """Read CHANGELOG.md as the branch's merge-base holds it, or write why not and give None."""
    shown = subprocess.run(
        [find_executable("git"), "show", f"{branch.merge_base}:{CHANGELOG}"],
        capture_output=True,
        check=False,
    )
    reason = str(shown.stderr, "utf-8", "replace").strip()
    if shown.returncode == 0:
        try:
            return Prose(str(shown.stdout, "utf-8"))
        except UnicodeDecodeError as exc:
            reason = str(exc)
    _ = sys.stderr.write(
        f"check-changelog: FAIL — {CHANGELOG} cannot be read at the merge-base "
        + f"{branch.merge_base}: {reason}\n"
    )
    return None


def versions_refused(prepared: list[ReleaseVersion]) -> bool:
    """Write the refusal for a branch preparing more than one release; say if it was."""
    if len(prepared) <= 1:
        return False
    _ = sys.stderr.write(
        "check-changelog: FAIL — the branch prepares more than one release: "
        + f"{', '.join(prepared)}.\nKeep one: reword or drop the earlier preparation commit, "
        + "then force-push the re-signed branch (git push --force-with-lease); never pull the "
        + "old one back.\n"
    )
    return True


def cut_refused(version: ReleaseVersion, changelog: Prose, base: Prose) -> bool:
    """Write the refusal for a release the CHANGELOG does not cut from its base; say if one was."""
    problem = cut_problem(changelog, base, version)
    if problem is None:
        return False
    _ = sys.stderr.write(
        f"check-changelog: FAIL — the branch prepares release {version}, and CHANGELOG.md "
        + f"{problem.found}.\n{problem.fix}\n"
    )
    return True


class _Options(argparse.Namespace):
    """What the command line asks for."""

    base: Revision


def main() -> ExitStatus:
    """Fail on an entry a record owes and lacks, a correction adding one, a probe or a cut amiss."""
    ap = argparse.ArgumentParser(description=DESCRIPTION)
    _ = ap.add_argument("base", nargs="?", default="main", help="comparison ref (default: main)")
    base = ap.parse_args(namespace=_Options()).base

    top = toplevel(TOOL)
    if top is None:
        return COULD_NOT_CHECK
    text = read_text(Path(top) / CHANGELOG)
    if text is None:
        return COULD_NOT_CHECK
    branch = read_branch(TOOL, base)
    if branch is None:
        return COULD_NOT_CHECK
    prepared = sorted(released(branch))
    corrects = corrected(branch)
    base_text: Prose | None = None
    if len(prepared) == 1 or corrects:
        base_text = base_changelog(branch)
        if base_text is None:
            return COULD_NOT_CHECK
    refused = [
        headers_refused(unreleased_headers(text)),
        probes_refused(text),
        overlong_refused(text),
        entry_refused(branch),
        versions_refused(prepared),
        base_text is not None and len(prepared) == 1 and cut_refused(prepared[0], text, base_text),
        base_text is not None and corrects and correction_refused(text, base_text),
    ]
    if any(refused):
        return ExitStatus(1)
    emit(
        f"check-changelog: ok (CHANGELOG.md is edited where a surface record changed since {base} "
        + "owes it an entry, a correction adds none, a release preparation is cut, and it "
        + "names no probe)"
    )
    return ExitStatus(0)


if __name__ == "__main__":
    sys.exit(main())
