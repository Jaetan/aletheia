# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The library's C entries, typed as the binding calls them.

``ctypes.CDLL`` gives each entry untyped arguments and an untyped result.
:func:`aletheia.client._ffi.open_library` sets every entry's ``argtypes`` and
``restype``, then views the library as :class:`AletheiaLibrary`.  Its bases,
one for each role an entry plays, are the one place those signatures are
written for the type checker.

A structure crosses by reference, made by ``ctypes.byref`` (``Reference``);
which structure each entry takes is checked by ctypes at the call, from the
entry's ``argtypes``.  A parameter is ``None``-able exactly where
``haskell-shim/include/aletheia.h`` documents an answer to a NULL.  A ``char *``
result is read as an address, ``None`` for NULL, and freed by
``aletheia_free_str``.
"""

from __future__ import annotations

from enum import IntEnum
from typing import TYPE_CHECKING, NewType, Protocol

if TYPE_CHECKING:
    import ctypes

    # ctypes names the result of ``byref`` and a ``POINTER(T)`` instance only
    # privately; these two imports are the binding's one use of each name.
    from ctypes import _CArgObject as Reference  # pyright: ignore[reportPrivateUsage]
    from ctypes import _Pointer as Pointer  # pyright: ignore[reportPrivateUsage]

    from aletheia.client._ffi import AbiVersion, KernelString
    from aletheia.common_types import AllocatedBytes, CoreCount

# The address of a session's state, as ``aletheia_init`` returns it.
SessionAddress = NewType("SessionAddress", int)

# The byte an entry that writes into ``out`` returns, as the library returns it.
StatusByte = NewType("StatusByte", int)


class EntryStatus(IntEnum):
    """What a status byte says.

    The header returns 0 on success and 1 on a refusal; any byte but 0 is read
    as a refusal, as every binding reads one.
    """

    ACCEPTED = 0
    REFUSED = 1

    @classmethod
    def _missing_(cls, value: object) -> EntryStatus:
        """Read any byte but 0 as a refusal."""
        del value
        return cls.REFUSED


class RuntimeEntries(Protocol):
    """The entries that start the runtime and read the library and the runtime."""

    def hs_init_with_rtsopts(self, argc: Reference, argv: Reference, /) -> None:
        """Start the GHC runtime with a command line: ``void(int *, char ***)``."""
        ...

    def rts_processors(self) -> CoreCount:
        """Return the CPUs the process may use, the runtime's ``getNumberOfProcessors``."""
        ...

    def aletheia_abi_version(self) -> AbiVersion:
        """Return the ABI version the library implements."""
        ...

    def aletheia_allocated_bytes(self) -> AllocatedBytes:
        """Return the bytes the runtime has allocated since it started."""
        ...


class SessionEntries(Protocol):
    """The entries that open a session, drive it and close it."""

    def aletheia_init(self) -> SessionAddress | None:
        """Open a session: its state's address."""
        ...

    def aletheia_close(self, state: ctypes.c_void_p, /) -> None:
        """Close a session and free its state."""
        ...

    def aletheia_process(
        self, state: ctypes.c_void_p, text: Reference | None, /
    ) -> KernelString | None:
        """Answer a JSON command: the reply's address."""
        ...

    def aletheia_send_frame(
        self, state: ctypes.c_void_p, frame: Reference | None, /
    ) -> KernelString | None:
        """Send a data frame to the stream: the reply's address."""
        ...

    def aletheia_send_error(
        self, state: ctypes.c_void_p, frame: Reference | None, /
    ) -> KernelString | None:
        """Send an error frame to the stream: the reply's address."""
        ...

    def aletheia_send_remote(
        self, state: ctypes.c_void_p, frame: Reference | None, /
    ) -> KernelString | None:
        """Send a remote frame to the stream: the reply's address."""
        ...

    def aletheia_start_stream(self, state: ctypes.c_void_p, /) -> KernelString | None:
        """Start the stream: the reply's address."""
        ...

    def aletheia_end_stream(self, state: ctypes.c_void_p, /) -> KernelString | None:
        """End the stream: the reply's address."""
        ...

    def aletheia_format_dbc(self, state: ctypes.c_void_p, /) -> KernelString | None:
        """Write the loaded DBC as text: the reply's address."""
        ...

    def aletheia_extract_signals(
        self, state: ctypes.c_void_p, frame: Reference | None, /
    ) -> KernelString | None:
        """Extract a frame's signals as JSON: the reply's address."""
        ...


class BinaryFrameEntries(Protocol):
    """The entries that read and write a payload in the packed binary layout."""

    def aletheia_build_frame_bin(
        self,
        state: ctypes.c_void_p,
        frame: Reference | None,
        values: Reference | None,
        out: Reference | None,
        /,
    ) -> StatusByte:
        """Build a payload from signal values into ``out``: 0, or 1 on a refusal."""
        ...

    def aletheia_update_frame_bin(
        self,
        state: ctypes.c_void_p,
        frame: Reference | None,
        values: Reference | None,
        out: Reference | None,
        /,
    ) -> StatusByte:
        """Rewrite signal values in a payload into ``out``: 0, or 1 on a refusal."""
        ...

    def aletheia_extract_signals_bin(
        self, state: ctypes.c_void_p, frame: Reference | None, out: Reference | None, /
    ) -> StatusByte:
        """Extract a frame's signals, packed, into ``out``: 0, or 1 on a refusal."""
        ...

    def aletheia_free_buf(self, data: Pointer[ctypes.c_uint8] | None, /) -> None:
        """Free the data ``aletheia_extract_signals_bin`` allocated."""
        ...


class SessionFreeEntries(Protocol):
    """The entries that need no session: number and property reads, and a string's release."""

    def aletheia_free_str(self, address: ctypes.c_void_p, /) -> None:
        """Free a string an entry returned, or a result structure's ``err``."""
        ...

    def aletheia_format_rational(self, value: Reference | None, /) -> KernelString | None:
        """Render a rational as every binding prints it: the string's address."""
        ...

    def aletheia_parse_decimal(
        self, text: Reference | None, out: Reference | None, /
    ) -> StatusByte:
        """Parse a decimal into ``out``: 0, or 1 on a refusal."""
        ...

    def aletheia_parse_time_bound(
        self, text: Reference | None, out: Reference | None, /
    ) -> StatusByte:
        """Parse a time bound into ``out``: 0, or 1 on a refusal."""
        ...

    def aletheia_check_property(
        self, text: Reference | None, out: Reference | None, /
    ) -> StatusByte:
        """Check a property's JSON into ``out``: 0, or 1 on a refusal."""
        ...


class AletheiaLibrary(
    RuntimeEntries, SessionEntries, BinaryFrameEntries, SessionFreeEntries, Protocol
):
    """``libaletheia-ffi.so`` once its entries' signatures are set: every role's entries."""
