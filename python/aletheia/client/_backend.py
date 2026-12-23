# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""The FFI boundary the client is given, so that a test can give it another.

The same boundary as Go's ``aletheia.Backend`` in ``go/aletheia/backend.go`` and
C++'s ``aletheia::IBackend`` in ``cpp/include/aletheia/backend.hpp``.

The protocol :class:`Backend` is what production code and tests both target,
structurally. :class:`FFIBackend` implements it over ``libaletheia-ffi.so``,
owning the loaded library, the reference to the GHC runtime and every ``ctypes``
call. :class:`MockBackend` implements it by replaying canned responses, for a
test that should not load the library, as Go's and C++'s mocks do.

A session's state is an ``int`` here, the address of what the kernel allocated,
and the client never looks inside it. Go passes the same address as an
``unsafe.Pointer``. C++ passes a ``BackendState``, a move-only handle that
closes the session when it goes out of scope, so that binding's call sites
neither hold nor release the address. :class:`FFIBackend` wraps the integer in
a ``ctypes.c_void_p`` at each call, and :class:`MockBackend` ignores it.
"""

from __future__ import annotations

import ctypes
from collections import deque
from typing import TYPE_CHECKING, NoReturn, Protocol, runtime_checkable

from aletheia.client._entries import EntryStatus
from aletheia.client._ffi import (
    AletheiaBuffer,
    AletheiaFrame,
    AletheiaSignalValues,
    AletheiaText,
    EntrySymbol,
    KernelString,
    RTSState,
    free_kernel_string,
    open_library,
    take_error_envelope,
    wire_rationals,
)
from aletheia.client._refusal import raise_entry_refusal
from aletheia.client._types import (
    AletheiaError,
    FFIError,
    StateError,
    encode_maybe_bool,
    validate_payload_length,
)
from aletheia.common_types import Prose
from aletheia.types import DLCCode

if TYPE_CHECKING:
    from fractions import Fraction
    from pathlib import Path

    from aletheia.client._entries import AletheiaLibrary


class BinaryPathUnsupportedError(AletheiaError):
    """Raised by a Backend whose binary FFI methods are not supported.

    Cross-binding parity with Go ``ErrBinaryPathUnsupported`` and the
    fallback contract documented in ``go/aletheia/client_stream.go``
    (``Client.ExtractSignals``): when
    a Backend cannot service a binary-output method (e.g. MockBackend's
    :meth:`MockBackend.extract_signals_bin`), the Client catches this
    sentinel and falls back to the JSON-out path.
    """


@runtime_checkable
class Backend(Protocol):
    """FFI boundary abstraction — DI seam for testability.

    Production code uses :class:`FFIBackend`; tests use :class:`MockBackend`
    or a hand-rolled implementation.

    Cross-binding shape: 13 methods, mirroring Go's ``Backend`` interface
    and C++'s ``IBackend`` virtual surface.  See ``docs/FEATURE_MATRIX.yaml``
    row ``backend_di_seam`` for the matrix-level cross-binding parity record.

    All response-bytes-returning methods return ``bytes`` (not ``str``) so
    the streaming hot path's ``result_bytes in _ACK_RESPONSES`` membership
    test stays one C-level memcmp per frame.  Decoding to ``str`` and JSON
    parsing happen in the Client only when the fast path missed.
    """

    def init(self) -> int:
        """Create a new session and return an opaque state handle.

        Returns the raw ``void*`` address as ``int``; the Client passes
        it back unchanged on every subsequent call.
        """
        raise NotImplementedError

    def close(self, state: int) -> None:
        """Free per-session state and release any associated RTS reference."""
        raise NotImplementedError

    def process(self, state: int, input_bytes: bytes) -> bytes:
        """Send a JSON command and return the JSON response bytes."""
        raise NotImplementedError

    # send_frame_binary / build_frame_bin / update_frame_bin (here + on
    # FFIBackend / MockBackend) carry a per-line PLR0913 noqa: arg lists are
    # fixed by the binary-FFI wire contract + mirror Go/C++, and
    # send_frame_binary is the per-frame hot path.  PLR0913 stays active for
    # all other code.
    def send_frame_binary(  # pylint: disable=too-many-arguments  # noqa: PLR0913
        self,
        state: int,
        *,
        timestamp: int,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
        brs: bool | None,
        esi: bool | None,
    ) -> bytes:
        """Send a CAN frame via the binary FFI; returns the JSON response.

        BRS / ESI (CAN-FD ISO 11898-1:2015 §10.4.2 / §10.4.3) are
        pass-through metadata — not consumed by the Agda kernel.
        """
        raise NotImplementedError

    def send_error_binary(self, state: int, timestamp: int) -> bytes:
        """Send a CAN error event (no ID, no payload)."""
        raise NotImplementedError

    def send_remote_binary(
        self,
        state: int,
        *,
        timestamp: int,
        can_id: int,
        extended: bool,
    ) -> bytes:
        """Send a CAN remote frame event (ID, no payload)."""
        raise NotImplementedError

    def start_stream_binary(self, state: int) -> bytes:
        """Begin streaming mode."""
        raise NotImplementedError

    def end_stream_binary(self, state: int) -> bytes:
        """Finalize streaming and return verdicts."""
        raise NotImplementedError

    def format_dbc_binary(self, state: int) -> bytes:
        """Return the loaded DBC as JSON."""
        raise NotImplementedError

    def extract_signals_binary(  # pylint: disable=too-many-arguments
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
    ) -> bytes:
        """Extract signals — JSON response on output (binding-friendly)."""
        raise NotImplementedError

    def build_frame_bin(  # pylint: disable=too-many-arguments  # noqa: PLR0913
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        indices: tuple[int, ...],
        values: tuple[Fraction, ...],
        expected_bytes: int,
    ) -> bytes:
        """Build a CAN frame returning raw payload bytes (no JSON)."""
        raise NotImplementedError

    def update_frame_bin(  # pylint: disable=too-many-arguments  # noqa: PLR0913
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
        indices: tuple[int, ...],
        values: tuple[Fraction, ...],
        expected_bytes: int,
    ) -> bytes:
        """Update specific signals in an existing frame returning raw payload bytes."""
        raise NotImplementedError

    def extract_signals_bin(  # pylint: disable=too-many-arguments
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
    ) -> bytes:
        """Extract signals — packed binary on output (fast path).

        May raise :class:`BinaryPathUnsupportedError` if this backend does
        not implement the binary-out variant (e.g. MockBackend).  The
        Client falls back to :meth:`extract_signals_binary` when this
        exception is raised.
        """
        raise NotImplementedError


# ---------------------------------------------------------------------------
# Internal helpers shared by FFIBackend
# ---------------------------------------------------------------------------


def _decode_and_free_response(
    lib: AletheiaLibrary, ptr: KernelString | None, entry: EntrySymbol
) -> bytes:
    """Read the C-string ``entry`` answered at ``ptr`` as ``bytes`` and free it.

    Common shape for every ``aletheia_*`` C function that returns a
    JSON response via a ``void*`` to a UTF-8 C string allocated by
    ``aletheia_free_str``-managed storage. A null string raises
    :class:`FFIError` reading ``<entry> returned null``.
    """
    try:
        raw = ctypes.c_char_p(ptr).value
        if raw is None:
            msg = f"{entry} returned null"
            raise FFIError(msg)
        return raw
    finally:
        free_kernel_string(lib, ptr)


def _decode_out_err(
    lib: AletheiaLibrary,
    out: AletheiaBuffer,
    prefix: str,
) -> NoReturn:
    """Free a failed buffer's ``err`` envelope and raise the error it carries.

    The error is the JSON envelope every entry answers with
    (``{"status": "error", "code": …, "message": …}``): the kernel's typed
    refusal, or the shim's own (``ffi_validation_error``, a NULL pointer or a
    buffer too small).  :func:`raise_entry_refusal` reads it: a bound refusal
    raises :class:`InputBoundExceededError`, any other a :class:`ProtocolError`
    carrying the envelope's ``code``, its text the kernel's message verbatim.
    A buffer without an ``err`` raises a :class:`ProtocolError` without a code,
    its text *prefix* and ``Unknown error``.
    """
    envelope = take_error_envelope(lib, out, Prose(f"{prefix}: Unknown error"))
    raise_entry_refusal(envelope)


def _payload_frame(
    *, can_id: int, extended: bool, dlc: int, data: bytes | bytearray
) -> AletheiaFrame:
    """Carry identifier, DLC and a copy of ``data`` in a frame with no timestamp or bus bits.

    Refuses a payload whose length is not the DLC's byte count, the one length
    the kernel accepts: the frame's ``data_len`` is a ``uint8_t`` and ctypes
    narrows silently, so a 264-byte payload would cross as 8 bytes.
    """
    _ = validate_payload_length(DLCCode(dlc), data)
    # `from_buffer_copy` is a single C-level memcpy; the frame keeps the
    # array alive for as long as the frame lives.
    data_array = (ctypes.c_uint8 * len(data)).from_buffer_copy(data)
    return AletheiaFrame(
        data=data_array,
        can_id=can_id,
        extended=1 if extended else 0,
        dlc=dlc,
        data_len=len(data),
    )


def _signal_values(
    indices: tuple[int, ...],
    values: tuple[Fraction, ...],
) -> AletheiaSignalValues:
    """Pack the signal indices and their values into one ``struct aletheia_signal_values``."""
    n = len(indices)
    return AletheiaSignalValues(
        indices=(ctypes.c_uint32 * n)(*indices),
        values=wire_rationals(values),
        count=n,
    )


# ---------------------------------------------------------------------------
# Production Backend
# ---------------------------------------------------------------------------


class FFIBackend:  # pylint: disable=too-many-public-methods
    """Production :class:`Backend` wrapping ``libaletheia-ffi.so`` via ctypes.

    Constructed eagerly: the shared library is ``dlopen``'d and the GHC
    runtime reference is acquired in :meth:`__init__`, the runtime starting
    there unless :func:`~aletheia.start_runtime` or another backend started
    it.  Mirrors C++ ``aletheia::make_ffi_backend(path)`` (lib loaded at
    factory time) and Go ``aletheia.NewFFIBackend(path, opts...)``
    (functional options pattern).

    Instances are reusable across multiple :class:`AletheiaClient` lifetimes:
    each ``init()`` returns a fresh state handle, and each ``close(state)``
    frees that handle's state and gives back one runtime reference, without
    unloading the .so.  The runtime starts once per process and is never
    stopped; every backend shares the module-level :class:`RTSState` count.
    """

    def __init__(
        self,
        *,
        rts_cores: int | None = None,
        lib_path: Path | None = None,
    ) -> None:
        """Load ``libaletheia-ffi.so`` and acquire a GHC runtime reference.

        Args:
            rts_cores: GHC runtime capabilities (``-N``), or ``None`` for the
                count running, 1 if nothing runs.  A runtime already up keeps
                its count, and another count asked of it logs a warning.
            lib_path: Explicit path to ``libaletheia-ffi.so``.  When
                ``None``, :func:`._ffi.find_ffi_library` resolves it from
                ``ALETHEIA_LIB`` / install config / build dir / cabal
                ``dist-newstyle``.

        Raises:
            FileNotFoundError: ``lib_path`` is None and no library found.
            PermissionError: Resolved library path is a symlink or
                group/world-writable (see :func:`._ffi._validate_lib_path`).
            ValidationError: ``rts_cores`` is outside 1 to the CPUs the
                process may use.

        """
        self._lib: AletheiaLibrary = open_library(lib_path)
        RTSState.acquire(self._lib, rts_cores)
        self._rts_cores = rts_cores if rts_cores is not None else RTSState.cores

    @property
    def rts_cores(self) -> int:
        """RTS capabilities this backend was configured for."""
        return self._rts_cores

    def init(self) -> int:
        """Allocate a fresh Agda session and return the raw ``void*`` address."""
        raw = self._lib.aletheia_init()
        if not raw:
            msg = "aletheia_init returned null"
            raise FFIError(msg)
        return raw

    def close(self, state: int) -> None:
        """Free per-session state and decrement the RTS refcount."""
        # ``state == 0`` would be a null pointer; the Client guards against
        # double-close, but stay defensive in case a test calls close(0).
        if state:
            self._lib.aletheia_close(ctypes.c_void_p(state))
        RTSState.release()

    def process(self, state: int, input_bytes: bytes) -> bytes:
        """Send a JSON command string and return the JSON response bytes."""
        text = AletheiaText(input_bytes, len(input_bytes))
        result_ptr = self._lib.aletheia_process(ctypes.c_void_p(state), ctypes.byref(text))
        return _decode_and_free_response(self._lib, result_ptr, EntrySymbol("aletheia_process"))

    def send_frame_binary(  # pylint: disable=too-many-arguments,too-many-locals  # noqa: PLR0913
        self,
        state: int,
        *,
        timestamp: int,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
        brs: bool | None,
        esi: bool | None,
    ) -> bytes:
        """Send a CAN data frame via the binary FFI; returns the JSON response bytes."""
        # The exact length rule, for the reason `_payload_frame` gives.
        _ = validate_payload_length(DLCCode(dlc), data)
        # `from_buffer_copy` is a single C-level memcpy; the varargs form
        # `(c_uint8 * N)(*data)` does O(N) Python-level per-byte coercion.
        data_array = (ctypes.c_uint8 * len(data)).from_buffer_copy(data)
        brs_pres, brs_val = encode_maybe_bool(b=brs)
        esi_pres, esi_val = encode_maybe_bool(b=esi)
        frame = AletheiaFrame(
            timestamp=timestamp,
            data=data_array,
            can_id=can_id,
            extended=1 if extended else 0,
            dlc=dlc,
            data_len=len(data),
            brs_present=brs_pres,
            brs_value=brs_val,
            esi_present=esi_pres,
            esi_value=esi_val,
        )
        result_ptr = self._lib.aletheia_send_frame(ctypes.c_void_p(state), ctypes.byref(frame))
        return _decode_and_free_response(self._lib, result_ptr, EntrySymbol("aletheia_send_frame"))

    def send_error_binary(self, state: int, timestamp: int) -> bytes:
        """Send a CAN error event; returns the JSON response bytes."""
        frame = AletheiaFrame(timestamp=timestamp)
        result_ptr = self._lib.aletheia_send_error(ctypes.c_void_p(state), ctypes.byref(frame))
        return _decode_and_free_response(self._lib, result_ptr, EntrySymbol("aletheia_send_error"))

    def send_remote_binary(
        self,
        state: int,
        *,
        timestamp: int,
        can_id: int,
        extended: bool,
    ) -> bytes:
        """Send a CAN remote frame; returns the JSON response bytes."""
        frame = AletheiaFrame(timestamp=timestamp, can_id=can_id, extended=1 if extended else 0)
        result_ptr = self._lib.aletheia_send_remote(ctypes.c_void_p(state), ctypes.byref(frame))
        return _decode_and_free_response(self._lib, result_ptr, EntrySymbol("aletheia_send_remote"))

    def start_stream_binary(self, state: int) -> bytes:
        """Begin streaming mode; returns the JSON response bytes."""
        return _decode_and_free_response(
            self._lib,
            self._lib.aletheia_start_stream(ctypes.c_void_p(state)),
            EntrySymbol("aletheia_start_stream"),
        )

    def end_stream_binary(self, state: int) -> bytes:
        """Finalize streaming; returns the JSON response bytes (per-property verdicts)."""
        return _decode_and_free_response(
            self._lib,
            self._lib.aletheia_end_stream(ctypes.c_void_p(state)),
            EntrySymbol("aletheia_end_stream"),
        )

    def format_dbc_binary(self, state: int) -> bytes:
        """Return the loaded DBC as JSON bytes (no JSON on input)."""
        return _decode_and_free_response(
            self._lib,
            self._lib.aletheia_format_dbc(ctypes.c_void_p(state)),
            EntrySymbol("aletheia_format_dbc"),
        )

    def extract_signals_binary(  # pylint: disable=too-many-arguments
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
    ) -> bytes:
        """Extract signals via the JSON-out path (no JSON on input)."""
        frame = _payload_frame(can_id=can_id, extended=extended, dlc=dlc, data=data)
        result_ptr = self._lib.aletheia_extract_signals(ctypes.c_void_p(state), ctypes.byref(frame))
        return _decode_and_free_response(
            self._lib, result_ptr, EntrySymbol("aletheia_extract_signals")
        )

    def build_frame_bin(  # pylint: disable=too-many-arguments,too-many-locals  # noqa: PLR0913
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        indices: tuple[int, ...],
        values: tuple[Fraction, ...],
        expected_bytes: int,
    ) -> bytes:
        """Build a CAN frame from signal values; returns the packed payload bytes."""
        frame = AletheiaFrame(can_id=can_id, extended=1 if extended else 0, dlc=dlc)
        packed = _signal_values(indices, values)
        out_buf = (ctypes.c_uint8 * expected_bytes)()
        out = AletheiaBuffer(data=out_buf, size=expected_bytes)
        status = EntryStatus(
            self._lib.aletheia_build_frame_bin(
                ctypes.c_void_p(state),
                ctypes.byref(frame),
                ctypes.byref(packed),
                ctypes.byref(out),
            )
        )
        if status is EntryStatus.REFUSED:
            _decode_out_err(self._lib, out, "build_frame failed")
        return ctypes.string_at(out_buf, size=out.size)

    def update_frame_bin(  # pylint: disable=too-many-arguments,too-many-locals  # noqa: PLR0913
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
        indices: tuple[int, ...],
        values: tuple[Fraction, ...],
        expected_bytes: int,
    ) -> bytes:
        """Update specified signals in ``data``; returns the new packed frame bytes."""
        frame = _payload_frame(can_id=can_id, extended=extended, dlc=dlc, data=data)
        packed = _signal_values(indices, values)
        out_buf = (ctypes.c_uint8 * expected_bytes)()
        out = AletheiaBuffer(data=out_buf, size=expected_bytes)
        status = EntryStatus(
            self._lib.aletheia_update_frame_bin(
                ctypes.c_void_p(state),
                ctypes.byref(frame),
                ctypes.byref(packed),
                ctypes.byref(out),
            )
        )
        if status is EntryStatus.REFUSED:
            _decode_out_err(self._lib, out, "update_frame failed")
        return ctypes.string_at(out_buf, size=out.size)

    def extract_signals_bin(  # pylint: disable=too-many-arguments
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
    ) -> bytes:
        """Extract signals via the binary path; returns the packed-binary buffer."""
        frame = _payload_frame(can_id=can_id, extended=extended, dlc=dlc, data=data)
        out = AletheiaBuffer()
        status = EntryStatus(
            self._lib.aletheia_extract_signals_bin(
                ctypes.c_void_p(state),
                ctypes.byref(frame),
                ctypes.byref(out),
            )
        )
        if status is EntryStatus.REFUSED:
            _decode_out_err(self._lib, out, "extract_signals failed")
        try:
            return ctypes.string_at(out.data, size=out.size)
        finally:
            self._lib.aletheia_free_buf(out.data)


# ---------------------------------------------------------------------------
# Mock Backend
# ---------------------------------------------------------------------------


_MOCK_SENTINEL_STATE: int = 0xDEADBEEF  # Non-null sentinel; mock ignores state value.


class MockBackend:  # pylint: disable=too-many-public-methods
    r"""In-memory :class:`Backend` replaying canned JSON responses.

    Cross-binding parity with Go ``aletheia.MockBackend`` (mock.go) and
    C++ ``aletheia::MockBackend`` (``cpp/src/detail/mock_backend.hpp``).
    Tracks ``FEATURE_MATRIX.yaml`` row ``mock_backend`` for the Python
    binding.

    Usage:

    ```python
    from aletheia import AletheiaClient, MockBackend

    # The kernel's parse_dbc reply carries every list of the DBC, here empty.
    parsed = (
        b'{"status":"success","warnings":[],"dbc":{"version":"","messages":[],'
        b'"signalGroups":[],"environmentVars":[],"valueTables":[],"nodes":[],'
        b'"comments":[],"attributes":[],"unresolvedValueDescs":[]}}'
    )
    backend = MockBackend([parsed, b'{"status":"ack"}'])  # parse_dbc, then send_frame
    with AletheiaClient(backend=backend) as client:
        client.parse_dbc(dbc)
        client.send_frame(0, 0x100, 1, b"\x00")

    assert len(backend.inputs) == 2
    ```

    Concurrency: instances are NOT thread-safe.  Each test should
    construct its own instance.  Cross-binding note: Go's MockBackend
    serializes through a Mutex; Python's stays GIL-protected for simple
    state mutations (deque + counter).  Tests requiring cross-thread mock
    coordination should layer a lock externally.
    """

    def __init__(self, responses: list[bytes] | None = None) -> None:
        """Pre-load the canned response queue.

        Args:
            responses: JSON response bytes returned one per call.  Empty
                / None queues an empty deque.  A call that finds the queue
                empty raises :class:`StateError` (an exhausted mock is a
                test-harness misconfiguration, never a fabricated default)
                — so every test must enqueue exactly one response per
                expected backend call.  Cross-binding parity: Go
                ``ErrState`` / Rust ``Error`` / C++ ``ErrorKind::State`` all
                error on an exhausted mock queue rather than inventing a
                response.

        """
        self._responses: deque[bytes] = deque(responses or [])
        self._inputs: list[bytes] = []

    @property
    def inputs(self) -> list[bytes]:
        """All JSON command bytes the Client has sent through this backend.

        Recorded by :meth:`process` and the binary-shim methods that
        marshal a JSON command before delegating.  Returns the live list
        — callers may snapshot via ``list(backend.inputs)`` if mutation
        between assertions is a concern.
        """
        return self._inputs

    def queue_response(self, response: bytes) -> None:
        """Append a canned response to the back of the queue."""
        self._responses.append(response)

    def clear(self) -> None:
        """Reset both the response queue and the recorded inputs."""
        self._responses.clear()
        self._inputs.clear()

    def _record_and_pop(self, input_bytes: bytes, op: str | None = None) -> bytes:
        """Record *input_bytes*, then pop and return the next queued response.

        Raises :class:`StateError` on an exhausted queue — a MockBackend
        that runs out of canned responses is a test-harness
        misconfiguration, NEVER a fabricated default that would let an
        under-provisioned test pass silently (cross-binding parity: Go
        ``ErrState`` / Rust ``Error`` / C++ ``ErrorKind::State``).  The
        input is appended to :attr:`inputs` BEFORE the raise, so the
        capture log stays populated on the starved call (mirroring Go,
        which records the input before erroring).

        The starved-operation name in the message is *op* when given (the
        JSON path passes ``"process"``); otherwise it defaults to the
        decoded *input_bytes*, which for every binary shim is the
        ``<binary:OP>`` sentinel it records — yielding a message byte-for-byte
        identical to the peer bindings.
        """
        self._inputs.append(input_bytes)
        if not self._responses:
            starved = op if op is not None else input_bytes.decode()
            msg = f"mock backend: no queued response for {starved}"
            raise StateError(msg)
        return self._responses.popleft()

    def init(self) -> int:
        """Return a non-zero sentinel state handle (mock keeps no per-state record)."""
        return _MOCK_SENTINEL_STATE

    def close(self, state: int) -> None:
        """No-op — mock does not retain per-session state."""
        del state

    def process(self, state: int, input_bytes: bytes) -> bytes:
        """Record the JSON input and return the next queued response."""
        del state
        return self._record_and_pop(input_bytes, "process")

    def send_frame_binary(  # pylint: disable=too-many-arguments  # noqa: PLR0913
        self,
        state: int,
        *,
        timestamp: int,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
        brs: bool | None,
        esi: bool | None,
    ) -> bytes:
        """Record a ``<binary:sendFrame>`` sentinel; return the queued response."""
        del state, timestamp, can_id, extended, dlc, data, brs, esi
        return self._record_and_pop(b"<binary:sendFrame>")

    def send_error_binary(self, state: int, timestamp: int) -> bytes:
        """Record a ``<binary:sendError>`` sentinel; return the queued response."""
        del state, timestamp
        return self._record_and_pop(b"<binary:sendError>")

    def send_remote_binary(
        self,
        state: int,
        *,
        timestamp: int,
        can_id: int,
        extended: bool,
    ) -> bytes:
        """Record a ``<binary:sendRemote>`` sentinel; return the queued response."""
        del state, timestamp, can_id, extended
        return self._record_and_pop(b"<binary:sendRemote>")

    def start_stream_binary(self, state: int) -> bytes:
        """Record a ``<binary:startStream>`` sentinel; return the queued response."""
        del state
        return self._record_and_pop(b"<binary:startStream>")

    def end_stream_binary(self, state: int) -> bytes:
        """Record a ``<binary:endStream>`` sentinel; return the queued response."""
        del state
        return self._record_and_pop(b"<binary:endStream>")

    def format_dbc_binary(self, state: int) -> bytes:
        """Record a ``<binary:formatDBC>`` sentinel; return the queued response."""
        del state
        return self._record_and_pop(b"<binary:formatDBC>")

    def extract_signals_binary(  # pylint: disable=too-many-arguments
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
    ) -> bytes:
        """Record a ``<binary:extractAllSignals>`` sentinel; return the queued response."""
        del state, can_id, extended, dlc, data
        return self._record_and_pop(b"<binary:extractAllSignals>")

    def build_frame_bin(  # pylint: disable=too-many-arguments  # noqa: PLR0913
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        indices: tuple[int, ...],
        values: tuple[Fraction, ...],
        expected_bytes: int,
    ) -> bytes:
        """Record a ``<binary:buildFrameBin>`` sentinel; return the queued packed frame bytes."""
        del state, can_id, extended, dlc, indices, values, expected_bytes
        # The next queued response is treated as the packed frame bytes.
        return self._record_and_pop(b"<binary:buildFrameBin>")

    def update_frame_bin(  # pylint: disable=too-many-arguments  # noqa: PLR0913
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
        indices: tuple[int, ...],
        values: tuple[Fraction, ...],
        expected_bytes: int,
    ) -> bytes:
        """Record a ``<binary:updateFrameBin>`` sentinel; return the queued packed frame bytes."""
        del state, can_id, extended, dlc, data, indices, values, expected_bytes
        return self._record_and_pop(b"<binary:updateFrameBin>")

    def extract_signals_bin(  # pylint: disable=too-many-arguments
        self,
        state: int,
        *,
        can_id: int,
        extended: bool,
        dlc: int,
        data: bytes | bytearray,
    ) -> bytes:
        """Raise :class:`BinaryPathUnsupportedError` to trigger JSON fallback.

        Mirrors Go ``MockBackend.ExtractSignalsBin`` returning
        ``ErrBinaryPathUnsupported`` (``go/aletheia/mock.go``); the Client
        catches the sentinel and falls back to JSON.
        """
        del state, can_id, extended, dlc, data
        raise BinaryPathUnsupportedError(
            "MockBackend does not implement the binary extraction path;"
            + " Client should fall back to JSON via extract_signals_binary."
        )


__all__ = [
    "Backend",
    "BinaryPathUnsupportedError",
    "FFIBackend",
    "MockBackend",
]
