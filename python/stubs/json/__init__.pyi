# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Type stubs for the standard library's json module.

Only covers the subset of json Aletheia uses. A parsed document is typed as the
JSON value it is, where the bundled stubs type it as unknown.
"""

from collections.abc import Callable, Iterator
from typing import IO, overload

from aletheia.types import JSONValue

# A document read with an object hook: each JSON object is what the hook made of it.
type JSONHooked[T] = T | str | int | float | bool | list[JSONHooked[T]] | None

class JSONDecodeError(ValueError):
    msg: str
    doc: str
    pos: int
    lineno: int
    colno: int
    def __init__(self, msg: str, doc: str, pos: int) -> None: ...

class JSONEncoder:
    item_separator: str
    key_separator: str
    skipkeys: bool
    ensure_ascii: bool
    check_circular: bool
    allow_nan: bool
    sort_keys: bool
    indent: int | str | None
    def __init__(
        self,
        *,
        skipkeys: bool = False,
        ensure_ascii: bool = True,
        check_circular: bool = True,
        allow_nan: bool = True,
        sort_keys: bool = False,
        indent: int | str | None = None,
        separators: tuple[str, str] | None = None,
        default: Callable[[object], object] | None = None,
    ) -> None: ...
    def default(self, o: object) -> object: ...
    def encode(self, o: object) -> str: ...
    def iterencode(self, o: object, _one_shot: bool = False) -> Iterator[str]: ...

def dumps(
    obj: object,
    *,
    skipkeys: bool = False,
    ensure_ascii: bool = True,
    check_circular: bool = True,
    allow_nan: bool = True,
    cls: type[JSONEncoder] | None = None,
    indent: int | str | None = None,
    separators: tuple[str, str] | None = None,
    default: Callable[[object], object] | None = None,
    sort_keys: bool = False,
) -> str: ...
def dump(
    obj: object,
    fp: IO[str],
    *,
    skipkeys: bool = False,
    ensure_ascii: bool = True,
    check_circular: bool = True,
    allow_nan: bool = True,
    cls: type[JSONEncoder] | None = None,
    indent: int | str | None = None,
    separators: tuple[str, str] | None = None,
    default: Callable[[object], object] | None = None,
    sort_keys: bool = False,
) -> None: ...
@overload
def loads(s: str | bytes | bytearray) -> JSONValue: ...
@overload
def loads[T](
    s: str | bytes | bytearray, *, object_hook: Callable[[dict[str, JSONHooked[T]]], T]
) -> JSONHooked[T]: ...
@overload
def load(fp: IO[str] | IO[bytes]) -> JSONValue: ...
@overload
def load[T](
    fp: IO[str] | IO[bytes], *, object_hook: Callable[[dict[str, JSONHooked[T]]], T]
) -> JSONHooked[T]: ...
