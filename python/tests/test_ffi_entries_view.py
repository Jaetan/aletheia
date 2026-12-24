# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The typed view of the library's entries, held to the signatures the loader sets.

:class:`AletheiaLibrary` writes each entry's signature for the type checker,
and :func:`configure_ffi_signatures` sets the ``argtypes`` and ``restype``
ctypes calls the entry with; nothing else ties the two.  Each member's
parameters and result, as the view's source spells them, are held to what
ctypes takes and answers for the types the loader set: an address result,
which ctypes reads as ``None`` for NULL, is typed with ``| None``; a status
byte as :data:`StatusByte`; a session as ``ctypes.c_void_p``; a structure or
an out-parameter as a reference.  A status byte is read as the header reads
it: 0 accepts and any other byte refuses.
"""

from __future__ import annotations

import ast
import ctypes
import inspect
from typing import TYPE_CHECKING, NamedTuple, NewType

import pytest
from _c_entries import EntryName, configured_entry, configured_library

from aletheia.client._entries import AletheiaLibrary, EntryStatus, StatusByte
from aletheia.client._ffi import find_ffi_library

if TYPE_CHECKING:
    from _ctypes import CFuncPtr

# A type as the view's source spells it.
Annotation = NewType("Annotation", str)

# One way a member of the view and the entry the loader configured disagree.
Disagreement = NewType("Disagreement", str)


class _Signature(NamedTuple):
    """A member of the view: its parameters' types, past ``self``, and its result's."""

    parameters: tuple[Annotation, ...]
    result: Annotation


def _view() -> dict[EntryName, _Signature]:
    """Read each member of :class:`AletheiaLibrary` and of its bases from the view's source."""
    view: dict[EntryName, _Signature] = {}
    for role in inspect.getmro(AletheiaLibrary):
        if role.__module__ == AletheiaLibrary.__module__:
            (cls,) = ast.parse(inspect.getsource(role)).body
            assert isinstance(cls, ast.ClassDef)
            view |= _members(cls)
    return view


def _members(cls: ast.ClassDef) -> dict[EntryName, _Signature]:
    """Read each member one class of the view declares."""
    view: dict[EntryName, _Signature] = {}
    for member in cls.body:
        if not isinstance(member, ast.FunctionDef):
            continue
        _, *parameters = [*member.args.posonlyargs, *member.args.args]
        assert member.returns is not None, member.name
        view[EntryName(member.name)] = _Signature(
            tuple(
                Annotation(ast.unparse(parameter.annotation) if parameter.annotation else "")
                for parameter in parameters
            ),
            Annotation(ast.unparse(member.returns)),
        )
    return view


# The types the view may give a parameter: a session, the bytes a binary
# result holds, and any other pointer, which ctypes takes a reference for.
_SESSION = frozenset({Annotation("ctypes.c_void_p")})
_BYTES = ctypes.POINTER(ctypes.c_uint8)
_BYTES_POINTER = frozenset(
    {Annotation("Pointer[ctypes.c_uint8]"), Annotation("Pointer[ctypes.c_uint8] | None")}
)
_REFERENCE = frozenset({Annotation("Reference"), Annotation("Reference | None")})


def _result_types(entry: CFuncPtr) -> frozenset[Annotation]:
    """Return the types the view may give the result ctypes answers for ``entry``'s ``restype``."""
    restype = entry.restype
    if restype is ctypes.c_void_p:
        return frozenset({Annotation("KernelString | None"), Annotation("SessionAddress | None")})
    if restype is ctypes.c_int8:
        return frozenset({Annotation("StatusByte")})
    if restype is ctypes.c_uint32:
        return frozenset({Annotation("AbiVersion"), Annotation("CoreCount")})
    if restype is ctypes.c_uint64:
        return frozenset({Annotation("AllocatedBytes")})
    if restype is None:
        return frozenset({Annotation("None")})
    return frozenset()


def _disagreements(name: EntryName, entry: CFuncPtr, member: _Signature) -> list[Disagreement]:
    """Say each way the view's ``member`` and the configured ``entry`` disagree."""
    argtypes = entry.argtypes
    if len(argtypes) != len(member.parameters):
        return [
            Disagreement(f"{name}: {len(argtypes)} argtypes, {len(member.parameters)} parameters")
        ]
    found: list[Disagreement] = []
    for at, (argtype, annotation) in enumerate(zip(argtypes, member.parameters, strict=True)):
        if argtype is ctypes.c_void_p:
            allowed = _SESSION
        elif argtype is _BYTES:
            allowed = _BYTES_POINTER
        else:
            allowed = _REFERENCE
        if annotation not in allowed:
            found.append(
                Disagreement(f"{name}: parameter {at + 1} {annotation} for {argtype.__name__}")
            )
    if member.result not in _result_types(entry):
        found.append(Disagreement(f"{name}: result {member.result} for {entry.restype}"))
    return found


def _configured(lib: ctypes.CDLL) -> list[EntryName]:
    """Name each entry the loader reached on ``lib``.

    ctypes keeps each entry it was asked for as an attribute of the library, so
    the entries are the public names the library holds and its class does not.
    """
    held = set(dir(lib)) - set(dir(type(lib)))
    return sorted(EntryName(name) for name in held if not name.startswith("_"))


def test_the_view_names_each_entry_the_loader_configures_and_no_other() -> None:
    """The view and the loader name the same entries, so no member goes unchecked."""
    assert sorted(_view()) == _configured(configured_library(find_ffi_library()))


def test_each_member_of_the_view_types_what_its_configured_entry_takes_and_answers() -> None:
    """Every member's parameters and result are types ctypes takes and answers for its entry."""
    lib = configured_library(find_ffi_library())
    found = [
        disagreement
        for name, member in _view().items()
        for disagreement in _disagreements(name, configured_entry(lib, name), member)
    ]
    assert found == []


@pytest.mark.parametrize(
    ("byte", "status"),
    [
        (StatusByte(0), EntryStatus.ACCEPTED),
        (StatusByte(1), EntryStatus.REFUSED),
        (StatusByte(2), EntryStatus.REFUSED),
        (StatusByte(-1), EntryStatus.REFUSED),
    ],
    ids=["zero", "one", "two", "minus-one"],
)
def test_a_status_byte_but_zero_is_a_refusal(byte: StatusByte, status: EntryStatus) -> None:
    """0 accepts, and any other byte an entry answers refuses.

    The header and every binding read a status byte so.
    """
    assert EntryStatus(byte) is status
