# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Checked reads of a parsed JSON or TOML document, each by the path of what it reads.

A path is the keys that lead from the document to a value, and an item's place
where the way goes through a list.  Each reader returns the value its path
leads to, held to one kind, and refuses any other value, or none, with a
message that names the path.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, LiteralString, NewType

from tools._common import TomlString

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from tools._common import TomlValue

    from aletheia.types import JSONValue

# A key or a string of a document, its numbers, and an item's place in a list, from 0.
DocumentText = NewType("DocumentText", str)
DocumentInteger = NewType("DocumentInteger", int)
DocumentNumber = NewType("DocumentNumber", float)
ItemPlace = NewType("ItemPlace", int)

type Step = LiteralString | DocumentText | ItemPlace
type Value = JSONValue | TomlValue


class DocumentShapeError(ValueError):
    """A document that does not hold, at the path the message names, what its reader wants."""


def _at(document: Value, path: tuple[Step, ...]) -> Value:
    """Return the value ``path`` leads to, None where it leads to none."""
    value = document
    for step in path:
        if isinstance(value, dict) and isinstance(step, str):
            value = value.get(TomlString(step))
        elif isinstance(value, list) and isinstance(step, int) and step < len(value):
            value = value[step]
        else:
            return None
    return value


def _refusal(path: tuple[Step, ...], kind: Prose) -> DocumentShapeError:
    """Name the path, and the kind its value is not."""
    return DocumentShapeError(f"{'.'.join(map(str, path)) or 'the document'} is not {kind}")


def table(document: Value, *path: Step) -> dict[DocumentText, Value]:
    """Return the mapping at ``path``: a JSON object or a TOML table."""
    value = _at(document, path)
    if not isinstance(value, dict):
        raise _refusal(path, Prose("a mapping"))
    return {DocumentText(key): item for key, item in value.items()}


def items(document: Value, *path: Step) -> list[Value]:
    """Return the list at ``path``."""
    value = _at(document, path)
    if not isinstance(value, list):
        raise _refusal(path, Prose("a list"))
    return list(value)


def text(document: Value, *path: Step) -> DocumentText:
    """Return the string at ``path``."""
    value = _at(document, path)
    if not isinstance(value, str):
        raise _refusal(path, Prose("a string"))
    return DocumentText(value)


def texts(document: Value, *path: Step) -> list[DocumentText]:
    """Return the list of strings at ``path``."""
    return [text(document, *path, ItemPlace(i)) for i in range(len(items(document, *path)))]


def integer(document: Value, *path: Step) -> DocumentInteger:
    """Return the whole number at ``path``, which a boolean is not."""
    value = _at(document, path)
    if not isinstance(value, int) or isinstance(value, bool):
        raise _refusal(path, Prose("a whole number"))
    return DocumentInteger(value)


def number(document: Value, *path: Step) -> DocumentNumber:
    """Return the number at ``path``, whole or not, which a boolean is not."""
    value = _at(document, path)
    if not isinstance(value, int | float) or isinstance(value, bool):
        raise _refusal(path, Prose("a number"))
    return DocumentNumber(value)
