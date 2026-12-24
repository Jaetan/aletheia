# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The library's C entries as the loader configures them, reached by name.

A test that reads an entry's declared argument types or result type, or calls
an entry with arguments of another type, reaches the function object ctypes
holds on the library.  ``getattr`` answers it untyped, so
:func:`configured_entry` names its type, in this one place.
"""

from __future__ import annotations

import ctypes
from typing import TYPE_CHECKING, NewType, cast

from aletheia.client._ffi import configure_ffi_signatures

if TYPE_CHECKING:
    from _ctypes import CFuncPtr
    from pathlib import Path

# An entry's name on the library: the symbol the header names, or the name the
# loader binds a runtime entry under.
EntryName = NewType("EntryName", str)


def configured_library(path: Path) -> ctypes.CDLL:
    """Open the library at ``path`` with every entry's signature set, as ctypes holds it."""
    lib = ctypes.CDLL(str(path))
    _ = configure_ffi_signatures(lib)
    return lib


def configured_entry(lib: ctypes.CDLL, name: EntryName) -> CFuncPtr:
    """Return the function object ``lib`` holds for the entry ``name``."""
    return cast("CFuncPtr", getattr(lib, name))
