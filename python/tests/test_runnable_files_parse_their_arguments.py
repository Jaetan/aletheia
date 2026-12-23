# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Every runnable Python file parses its arguments, so ``--help`` describes it and runs nothing.

A program that reads no argument takes ``--help``, or a mistyped flag, as
nothing and does its job: a mutation sweep, the git hooks installed, minutes
of work where the reader asked what the tool does.  An ``argparse`` parser
answers ``--help`` with its description and refuses an argument it does not
know with exit 2.  A file is runnable when its module body holds an
``if __name__ == "__main__":`` block, and it parses its arguments when it
calls a parser's ``parse_args`` or ``parse_known_args``.  The exemptions hand
their arguments to another parser, or read them by position, where ``--help``
names nothing they can use and they exit non-zero; ``.archive/`` holds review
records no lane runs.

A program reads its options into a class of its own, a subclass of
``argparse.Namespace`` that gives each option a field with a type.  The type
checker believes that class whatever the parser does, so each program is
started here and stopped where it would read its command line, and its class
is held to its parser: the same names, a type every value the parser gives
belongs to, and None exactly where the parser can give None.
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import runpy
import sys
from enum import Enum
from pathlib import Path
from types import GenericAlias, UnionType
from typing import (
    TYPE_CHECKING,
    Final,
    Literal,
    NewType,
    NoReturn,
    TypeAliasType,
    cast,
    get_args,
    get_origin,
    get_type_hints,
    override,
)

import pytest

from tools._common import RelPath, git_ls_files

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Iterable, Mapping, Sequence

    from tools._common import CommandWord

_REPO: Final = Path(__file__).resolve().parents[2]

# Every runnable file that reads its arguments without a parser of its own, and why.
_EXEMPT: Final[dict[RelPath, Prose]] = {
    RelPath("benchmarks/compare.py"): Prose(
        "its arguments are result files: --help names none it can read, so it exits 1"
    ),
    RelPath("python/tests/_residency_child.py"): Prose(
        "a test's child: --help alone stops on the missing second argument"
    ),
    RelPath("python/tests/fuzz/fuzz_dbc_to_json.py"): Prose("libFuzzer parses its flags"),
    RelPath("python/tests/fuzz/fuzz_iter_can_log.py"): Prose("libFuzzer parses its flags"),
    RelPath("python/tests/fuzz/fuzz_parse_response.py"): Prose("libFuzzer parses its flags"),
    RelPath("tools/_guarded_run.py"): Prose(
        "its first argument is a list of descriptors, which --help is not"
    ),
    RelPath("tools/warm_check_properties.py"): Prose(
        "its arguments are modules: --help is one agda cannot load, so it exits 1"
    ),
}

_PARSE_CALLS: Final = frozenset({"parse_args", "parse_known_args"})


def _is_runnable(module: ast.Module) -> bool:
    """Say whether the module body holds an ``if __name__ == "__main__":`` block."""
    for node in module.body:
        if not isinstance(node, ast.If) or not isinstance(node.test, ast.Compare):
            continue
        sides = [node.test.left, *node.test.comparators]
        names = {side.id for side in sides if isinstance(side, ast.Name)}
        values = {side.value for side in sides if isinstance(side, ast.Constant)}
        if names == {"__name__"} and values == {"__main__"}:
            return True
    return False


def _parses_arguments(module: ast.Module) -> bool:
    """Say whether the module calls a parser's ``parse_args`` or ``parse_known_args``."""
    return any(
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Attribute)
        and node.func.attr in _PARSE_CALLS
        for node in ast.walk(module)
    )


def _findings(
    modules: Mapping[RelPath, ast.Module], exempt: Mapping[RelPath, Prose]
) -> list[Prose]:
    """Name each runnable file without a parser, and each exemption no file needs."""
    found: list[Prose] = []
    runnable: set[RelPath] = set()
    for rel, module in sorted(modules.items()):
        if not _is_runnable(module):
            continue
        runnable.add(rel)
        parses = _parses_arguments(module)
        if rel in exempt and parses:
            found.append(Prose(f"{rel}: exempt, yet it parses its arguments: drop its row"))
        elif rel not in exempt and not parses:
            found.append(Prose(f"{rel}: runs on any argument, --help included: give it a parser"))
    found.extend(
        Prose(f"{rel}: exempt, yet no runnable file of the tree: drop its row")
        for rel in sorted(set(exempt) - runnable)
    )
    return found


@pytest.mark.process(
    "git's own index decides which Python files are tracked, so only git lists the"
    + " runnable files held to a parser"
)
def test_every_runnable_file_parses_its_arguments() -> None:
    """Over the tracked tree, every runnable file parses its arguments or has an exemption."""
    assert not _findings(_tracked_modules(), _EXEMPT)


def _tracked_modules() -> dict[RelPath, ast.Module]:
    files = [rel for rel in git_ls_files(_REPO, "*.py") if not rel.startswith(".archive/")]
    return {rel: ast.parse((_REPO / rel).read_text(encoding="utf-8"), rel) for rel in files}


_RUNS: Final = 'import sys\n\nif __name__ == "__main__":\n    sys.exit(0)\n'
_PARSES: Final = (
    'import argparse\n\nif __name__ == "__main__":\n    argparse.ArgumentParser().parse_args()\n'
)


def test_a_runnable_file_without_a_parser_is_named() -> None:
    """A parser named in a comment or a string does not count; a library file is not runnable."""
    modules = {
        RelPath("bare.py"): ast.parse(_RUNS),
        RelPath("comment.py"): ast.parse(_RUNS + "# p.parse_args()\nNOTE = 'p.parse_args()'\n"),
        RelPath("library.py"): ast.parse("def main() -> int:\n    return 0\n"),
        RelPath("parses.py"): ast.parse(_PARSES),
        RelPath("known.py"): ast.parse(_PARSES.replace("parse_args", "parse_known_args")),
        RelPath("reversed.py"): ast.parse(
            _RUNS.replace('__name__ == "__main__"', '"__main__" == __name__')
        ),
    }
    assert _findings(modules, {}) == [
        "bare.py: runs on any argument, --help included: give it a parser",
        "comment.py: runs on any argument, --help included: give it a parser",
        "reversed.py: runs on any argument, --help included: give it a parser",
    ]


def test_a_main_block_in_a_string_or_a_function_makes_no_runnable_file() -> None:
    """A hook body a file writes out, or a block nested in a function, is not the file's own."""
    nested = "def run() -> None:\n" + "".join(f"    {line}\n" for line in _RUNS.splitlines())
    modules = {
        RelPath("template.py"): ast.parse(f'HOOK = """\n{_RUNS}"""\n'),
        RelPath("nested.py"): ast.parse(nested),
    }
    assert not _findings(modules, {})


def test_an_exemption_no_file_needs_is_named() -> None:
    """A row for a file that parses its arguments, or for no runnable file, is stale."""
    modules = {RelPath("bare.py"): ast.parse(_RUNS), RelPath("parses.py"): ast.parse(_PARSES)}
    exempt = {
        RelPath("bare.py"): Prose("reads its arguments by hand"),
        RelPath("parses.py"): Prose("parses them after all"),
        RelPath("gone.py"): Prose("was deleted"),
    }
    assert _findings(modules, exempt) == [
        "parses.py: exempt, yet it parses its arguments: drop its row",
        "gone.py: exempt, yet no runnable file of the tree: drop its row",
    ]


# An option's name on the parsed object, and the text or the number an option holds.
OptionName = NewType("OptionName", str)
OptionText = NewType("OptionText", str)
OptionNumber = NewType("OptionNumber", int)
# What a parser hands an option, and the type its field is given.  argparse types neither, so each
# is named by a cast where it is read.
type _Given = bool | OptionNumber | OptionText | Path | Enum | list[_Given] | None
type _Hint = type[_Given] | NewType | TypeAliasType | UnionType | GenericAlias

# The words an option without choices is given, the first its converter takes: a number, a path and
# a name at once, then a share K/N.
_WORDS: Final = ("7", "1/2")


class _ReachedError(BaseException):
    """A program's parser and the class of its options, raised where it would read them."""

    def __init__(
        self, parser: argparse.ArgumentParser, options: type[argparse.Namespace] | None
    ) -> None:
        super().__init__()
        self.parser: Final = parser
        self.options: Final = options
        # Read while the program runs: the names of its hints are its own module's.
        self.hints: Final = cast(
            "dict[OptionName, _Hint]", get_type_hints(options) if options else {}
        )


def _reach(
    parser: argparse.ArgumentParser,
    _words: Sequence[CommandWord] | None = None,
    namespace: argparse.Namespace | None = None,
) -> NoReturn:
    raise _ReachedError(parser, None if namespace is None else type(namespace))


def _default_of(option: argparse.Action) -> _Given:
    """Read the value the parser gives where the option is absent."""
    return cast("_Given", option.default)


def _options_of(parser: argparse.ArgumentParser) -> list[argparse.Action]:
    """List the parser's options, as it hands each one to the formatter of its help."""
    kept: list[argparse.Action] = []

    class _Keeper(argparse.HelpFormatter):
        @override
        def add_argument(self, action: argparse.Action) -> None:
            # ``--help`` and ``--version`` end the program, leaving nothing to read.
            if _default_of(action) is not argparse.SUPPRESS:
                kept.append(action)

    parser.formatter_class = _Keeper
    _ = parser.format_help()
    return kept


def _fits(value: _Given, hint: _Hint) -> bool:
    """Say whether the value belongs to the type."""
    if isinstance(hint, NewType):
        return _fits(value, hint.__supertype__)
    if isinstance(hint, TypeAliasType):
        return _fits(value, cast("_Hint", hint.__value__))
    if isinstance(hint, type):
        return hint is bool if isinstance(value, bool) else hint in type(value).__mro__
    parts: tuple[_Hint, ...] = get_args(hint)
    if get_origin(hint) is Literal:
        return value in parts
    if get_origin(hint) is list:
        return isinstance(value, list) and all(_fits(item, parts[0]) for item in value)
    return any(_fits(value, part) for part in parts)


def _every_option_of(parser: argparse.ArgumentParser) -> list[argparse.Action]:
    """List the parser's options, then those of each of its subcommands."""
    own = _options_of(parser)
    subcommands = [
        subcommand
        for option in own
        if option.nargs == argparse.PARSER
        for subcommand in cast("dict[OptionText, argparse.ArgumentParser]", option.choices).values()
    ]
    return [*own, *(option for inner in subcommands for option in _every_option_of(inner))]


def _taken(option: argparse.Action) -> list[_Given]:
    """List what the option's words become: each choice, or the first word its converter takes."""
    if option.choices is not None:
        return list(cast("Iterable[_Given]", option.choices))
    if not callable(option.type):
        return [OptionText(_WORDS[0])]
    for word in _WORDS:
        with contextlib.suppress(ValueError, argparse.ArgumentTypeError):
            return [cast("_Given", option.type(word))]
    message = f"{option.dest}: its converter takes none of the words {_WORDS}"
    raise AssertionError(message)


def _given(option: argparse.Action, parser: argparse.ArgumentParser) -> list[_Given]:
    """List what the parsed object holds after the option is given, for each way to give it."""
    if option.nargs == argparse.PARSER:
        return _taken(option)
    values: list[_Given] = []
    for flag in option.option_strings or [None]:
        for taken in _taken(option):
            holder = argparse.Namespace()
            option(parser, holder, [taken], flag)
            held = cast("_Given", vars(holder)[option.dest])
            # The parser hands an option of one word the word alone, not a list that holds it.
            one_word = option.nargs in {None, argparse.OPTIONAL}
            values.append(held[0] if one_word and isinstance(held, list) else held)
    return values


def _absent(option: argparse.Action) -> list[_Given]:
    """List what the parsed object holds where the option is not given, nothing if it must be."""
    if option.required:
        return []
    default = _default_of(option)
    if default is None and not option.option_strings and option.nargs == argparse.ZERO_OR_MORE:
        return [[]]
    if isinstance(default, str) and callable(option.type):
        return [cast("_Given", option.type(default))]
    return [default]


def _misfits(reached: _ReachedError) -> list[Prose]:
    """Name each way the class of a program's options differs from what its parser gives."""
    options = _every_option_of(reached.parser)
    if not options:
        return []
    if reached.options is None:
        return [Prose("reads its options into no class of its own")]
    names = {OptionName(option.dest) for option in options}
    found = [Prose(f"{name}: an option without a field") for name in names - reached.hints.keys()]
    found += [Prose(f"{name}: a field without an option") for name in reached.hints.keys() - names]
    for name in names & reached.hints.keys():
        hint = reached.hints[name]
        values = [
            value
            for option in options
            if option.dest == name
            for value in (*_given(option, reached.parser), *_absent(option))
        ]
        if hasattr(reached.options, name):
            values.append(cast("_Given", getattr(reached.options, name)))
            if any(option.dest == name for option in _options_of(reached.parser)):
                found.append(Prose(f"{name}: the class's default hides the parser's"))
        found += [
            Prose(f"{name}: the parser gives {value!r}, which its field does not allow")
            for value in values
            if not _fits(value, hint)
        ]
        if None not in values and _fits(None, hint):
            found.append(Prose(f"{name}: never None, which its field allows"))
    return sorted(set(found))


def _started(program: Path, monkeypatch: pytest.MonkeyPatch) -> _ReachedError | None:
    """Start the program as a command would, up to the point where it reads its command line."""
    with monkeypatch.context() as patch:
        patch.setattr(argparse.ArgumentParser, "parse_args", _reach)
        patch.setattr(argparse.ArgumentParser, "parse_known_args", _reach)
        patch.setattr(sys, "argv", [str(program)])
        if not (program.parent / "__init__.py").exists():
            patch.setattr(sys, "path", [str(program.parent), *sys.path])
        try:
            _ = runpy.run_path(str(program), run_name="__main__")
        except _ReachedError as reached:
            return reached
    return None


@pytest.mark.process(
    "git's own index decides which Python files are tracked, so only git lists the"
    + " programs whose options are held to their class"
)
def test_every_program_types_its_options_as_its_parser_gives_them(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Over the tracked tree, each program's class of options says what its parser gives."""
    found: list[Prose] = []
    for rel, module in sorted(_tracked_modules().items()):
        if rel in _EXEMPT or not (_is_runnable(module) or rel.endswith("/__main__.py")):
            continue
        reached = _started(_REPO / rel, monkeypatch)
        if reached is None:
            found.append(Prose(f"{rel}: ends before it reads its command line"))
        else:
            found += [Prose(f"{rel}: {misfit}") for misfit in _misfits(reached)]
    assert found == []


type _Mode = Literal["fast", "slow"]


class _Told(argparse.Namespace):
    """A class of options for a parser of each kind of option."""

    runs: OptionNumber
    log: Path | None
    names: list[OptionText]
    paths: list[Path]
    seen: list[OptionText] | None
    quick: bool
    colour: bool | None
    mode: _Mode
    base: OptionText
    version: OptionText


def _telling_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser()
    _ = parser.add_argument("--runs", type=int, default=5)
    _ = parser.add_argument("--log", type=Path)
    _ = parser.add_argument("names", nargs="+")
    _ = parser.add_argument("paths", nargs="*", type=Path)
    _ = parser.add_argument("--seen", action="append")
    _ = parser.add_argument("--quick", action="store_true")
    _ = parser.add_argument("--colour", action=argparse.BooleanOptionalAction)
    _ = parser.add_argument("--mode", choices=("fast", "slow"), required=True)
    _ = parser.add_argument("base", nargs="?", default="main")
    _ = parser.add_argument("version")
    return parser


def test_a_class_that_says_what_its_parser_gives_is_passed() -> None:
    """Each kind of option is read: one word, several, repeated, a switch, a choice, a default."""
    assert _misfits(_ReachedError(_telling_parser(), _Told)) == []


def test_a_parser_without_options_needs_no_class() -> None:
    """``--help`` and ``--version`` leave nothing on the parsed object."""
    parser = argparse.ArgumentParser()
    _ = parser.add_argument("--version", action="version", version="1")
    assert _misfits(_ReachedError(parser, None)) == []
    assert _misfits(_ReachedError(_telling_parser(), None)) == [
        "reads its options into no class of its own"
    ]


class _Mistold(argparse.Namespace):
    """A class of options whose every field is wrong about :func:`_mistelling_parser`."""

    runs: OptionNumber
    log: Path
    names: OptionText
    seen: list[OptionText]
    quick: bool | None
    mode: _Mode
    preset: OptionNumber = OptionNumber(1)
    gone: Path


def _mistelling_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser()
    _ = parser.add_argument("--runs", default="5")
    _ = parser.add_argument("--log", type=Path)
    _ = parser.add_argument("names", nargs="+")
    _ = parser.add_argument("--seen", action="append")
    _ = parser.add_argument("--quick", action="store_true")
    _ = parser.add_argument("--mode", choices=("fast", "slow", "auto"), required=True)
    _ = parser.add_argument("--preset", type=int, default=2)
    _ = parser.add_argument("--new", type=int, default=0)
    return parser


def test_each_way_a_class_misleads_is_named() -> None:
    """A text for a number, an absent value, a list, a choice, a hidden default, a name."""
    assert _misfits(_ReachedError(_mistelling_parser(), _Mistold)) == [
        "gone: a field without an option",
        "log: the parser gives None, which its field does not allow",
        "mode: the parser gives 'auto', which its field does not allow",
        "names: the parser gives ['7'], which its field does not allow",
        "new: an option without a field",
        "preset: the class's default hides the parser's",
        "quick: never None, which its field allows",
        "runs: the parser gives '5', which its field does not allow",
        "runs: the parser gives '7', which its field does not allow",
        "seen: the parser gives None, which its field does not allow",
    ]


class _Commanded(argparse.Namespace):
    """The options of two subcommands, one of which takes no workbook."""

    command: Literal["check", "write"]
    path: Path
    book: Path | None = None


def test_the_options_of_every_subcommand_are_read() -> None:
    """A subcommand's option is held as its own, and the class may say what the others leave."""
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    check = commands.add_parser("check")
    _ = check.add_argument("path", type=Path)
    _ = check.add_argument("--book", type=Path, required=True)
    write = commands.add_parser("write")
    _ = write.add_argument("path")
    assert _misfits(_ReachedError(parser, _Commanded)) == [
        "path: the parser gives '7', which its field does not allow"
    ]
