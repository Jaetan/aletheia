# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Plant a wrong value in a parsed document, and read what a format's reader says of it."""

from __future__ import annotations

from typing import TYPE_CHECKING

import pytest

from tools._documents import DocumentShapeError

from aletheia.common_types import Prose

if TYPE_CHECKING:
    from collections.abc import Callable

    from tools._documents import Step, Value

    from aletheia.types import JSONValue


def planted(document: JSONValue, value: JSONValue, *path: Step) -> JSONValue:
    """Return a copy of ``document`` that holds ``value`` at ``path``, which must lead somewhere."""
    if not path:
        return value
    step, *rest = path
    if isinstance(document, dict) and isinstance(step, str):
        return {**document, step: planted(document[step], value, *rest)}
    if isinstance(document, list) and isinstance(step, int):
        inner = planted(document[step], value, *rest)
        return [*document[:step], inner, *document[step + 1 :]]
    msg = f"{step} leads nowhere in {document}"
    raise AssertionError(msg)


def refusal_of[T](read: Callable[[Value], T], document: JSONValue, *path: Step) -> Prose:
    """Return what ``read`` says of a copy of ``document`` that holds null at ``path``."""
    with pytest.raises(DocumentShapeError) as excinfo:
        _ = read(planted(document, None, *path))
    return Prose(str(excinfo.value))
