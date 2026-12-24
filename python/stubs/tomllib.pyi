# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Type stubs for the standard library's tomllib module.

Only covers the subset of tomllib Aletheia uses. A parsed document is typed as
the TOML table it is, where the bundled stubs type its values as unknown.
"""

from typing import IO

from tools._common import TomlTable

class TOMLDecodeError(ValueError):
    msg: str
    doc: str
    pos: int
    lineno: int
    colno: int
    def __init__(self, msg: str, doc: str, pos: int) -> None: ...

def load(fp: IO[bytes], /) -> TomlTable: ...
def loads(s: str, /) -> TomlTable: ...
