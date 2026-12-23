# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The readers of ``tools/_documents.py``: each kind found by its path, any other refused by it."""

from __future__ import annotations

import json
import tomllib
from typing import TYPE_CHECKING, Final

import pytest
from _planted_document import planted

from tools._documents import (
    DocumentShapeError,
    ItemPlace,
    integer,
    items,
    number,
    table,
    text,
    texts,
)

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Callable

    from tools._documents import Step, Value

    from aletheia.types import JSONValue

_JSON: Final = json.loads(
    '{"name": "a", "count": 3, "rate": 1.5, "on": true, "none": null,'
    + ' "words": ["x", "y"], "mixed": ["x", 1], "rows": [{"id": 7}], "in": {"side": {"k": "v"}}}'
)
_TOML: Final = tomllib.loads(
    'title = "t"\ncount = 4\n[tool.lint]\nnames = ["a", "b"]\n[[bin]]\nname = "first"\n'
)


def test_each_reader_returns_the_value_its_path_leads_to() -> None:
    """A path walks tables by key and lists by place, in a JSON document and a TOML one alike."""
    assert table(_JSON, "in") == {"side": {"k": "v"}}
    assert table(_JSON, "in", "side") == {"k": "v"}
    assert table(_JSON) == _JSON
    assert items(_JSON, "mixed") == ["x", 1]
    assert text(_JSON, "in", "side", "k") == "v"
    assert texts(_JSON, "words") == ["x", "y"]
    assert integer(_JSON, "count") == 3
    assert integer(_JSON, "rows", ItemPlace(0), "id") == 7
    assert (number(_JSON, "rate"), number(_JSON, "count")) == (1.5, 3)
    assert table(_TOML, "tool", "lint") == {"names": ["a", "b"]}
    assert texts(_TOML, "tool", "lint", "names") == ["a", "b"]
    assert text(_TOML, "bin", ItemPlace(0), "name") == "first"
    assert integer(_TOML, "count") == 4


@pytest.mark.parametrize(
    ("read", "document", "path", "refusal"),
    [
        (table, _JSON, ("name",), Prose("name is not a mapping")),
        (table, _JSON, ("none",), Prose("none is not a mapping")),
        (items, _JSON, ("in",), Prose("in is not a list")),
        (items, _JSON, (), Prose("the document is not a list")),
        (text, _JSON, ("count",), Prose("count is not a string")),
        (text, _JSON, ("absent",), Prose("absent is not a string")),
        (text, _JSON, ("name", "deeper"), Prose("name.deeper is not a string")),
        (text, _JSON, ("in", "absent", "k"), Prose("in.absent.k is not a string")),
        (text, _JSON, ("words", "x"), Prose("words.x is not a string")),
        (text, _JSON, ("words", ItemPlace(2)), Prose("words.2 is not a string")),
        (text, _JSON, ("in", ItemPlace(0)), Prose("in.0 is not a string")),
        (texts, _JSON, ("name",), Prose("name is not a list")),
        (texts, _JSON, ("mixed",), Prose("mixed.1 is not a string")),
        (integer, _JSON, ("rate",), Prose("rate is not a whole number")),
        (integer, _JSON, ("on",), Prose("on is not a whole number")),
        (number, _JSON, ("name",), Prose("name is not a number")),
        (number, _JSON, ("on",), Prose("on is not a number")),
        (table, _TOML, ("bin",), Prose("bin is not a mapping")),
        (text, _TOML, ("tool", "lint"), Prose("tool.lint is not a string")),
    ],
)
def test_a_value_of_another_kind_or_none_is_refused_by_its_path(
    read: Callable[..., Value], document: Value, path: tuple[Step, ...], refusal: Prose
) -> None:
    """The refusal names the whole path and the kind its reader wants, wherever the path ends."""
    with pytest.raises(DocumentShapeError) as excinfo:
        _ = read(document, *path)
    assert str(excinfo.value) == refusal


def test_a_planted_value_takes_one_place_and_leaves_the_others() -> None:
    """The copy differs from the document at the path alone, and the document is unchanged."""
    document: JSONValue = {"rows": [1, 2, 3], "name": "a"}
    assert planted(document, None, "rows", ItemPlace(1)) == {"rows": [1, None, 3], "name": "a"}
    assert document == {"rows": [1, 2, 3], "name": "a"}


def test_a_plant_that_leads_nowhere_is_an_error() -> None:
    """A path into a value that holds nothing cannot pass for a plant."""
    with pytest.raises(AssertionError, match=r"^deeper leads nowhere in a$"):
        _ = planted({"name": "a"}, None, "name", "deeper")
