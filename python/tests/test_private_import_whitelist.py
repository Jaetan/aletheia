# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Grep-guard for test files that reach into ``aletheia.client._*`` internals.

Every Python file under ``tests/`` is read, the helper modules and
``conftest.py`` included: a reach-through moved into a helper is still one.
Test modules are allowed to exercise implementation detail directly, but
each such import path is enumerated here so that a new reach-through
into a ``_``-prefixed module produces an explicit promote-or-justify
decision in the review round that added it — rather than silently
accumulating an undeclared private-API surface area.

How to extend:
    1. If the internal symbol has grown into genuine public API, promote
       it to the top-level ``aletheia`` package (the single canonical
       public surface) in the same commit.
    2. If it must stay private, add the (test_file, module, symbol)
       triple to ``_ALLOWED`` with a one-line justification above it.
"""

import ast
from pathlib import Path
from typing import NamedTuple

import aletheia.client

_TESTS_DIR = Path(__file__).parent


class PrivateImport(NamedTuple):
    """A sanctioned test reach-through into a private ``aletheia.client._*`` module."""

    test_file: str
    module: str
    symbol: str


# (test_file, private_module, symbol) triples. Each symbol is a concrete
# reach-through that has been consciously accepted.
_ALLOWED: frozenset[PrivateImport] = frozenset(
    PrivateImport(*_entry)
    for _entry in (
        # Structured-logging internals — per-event string catalogue is
        # implementation detail of Client.log_event; a drift test needs to
        # see the raw mapping to compare against the wire events.
        ("test_logging.py", "aletheia.client._log", "KNOWN_EVENTS"),
        ("test_logging.py", "aletheia.client._log", "LogEvent"),
        # The one emission function and the cache bound: the silent-default
        # test emits through the function every event goes through, and the
        # once-per-fill test fills the cache to its bound.
        ("test_logging.py", "aletheia.client._log", "log_event"),
        ("test_logging.py", "aletheia.client._types", "MAX_EXTRACT_CACHE"),
        # The command line's sink test writes the lines the client writes,
        # through the one emission function and its event names.
        ("test_cli_logging.py", "aletheia.client._log", "LogEvent"),
        ("test_cli_logging.py", "aletheia.client._log", "log_event"),
        # Cross-binding YAML parity gate — anchors the LogEvent enum to
        # docs/LOG_EVENTS.yaml (the SSOT shared with Go/C++). Same internal-
        # vocabulary justification as test_logging.py above.
        ("test_log_events_parity.py", "aletheia.client._log", "KNOWN_EVENTS"),
        ("test_log_events_parity.py", "aletheia.client._log", "LogEvent"),
        # Binary extraction buffer parser — exercised structurally to lock
        # the on-wire layout. If the parser grows stable consumers outside
        # the test suite, promote the symbols then.
        (
            "test_binary_extraction.py",
            "aletheia.client._client_bin",
            "ExtractionErrorCode",
        ),
        (
            "test_binary_extraction.py",
            "aletheia.client._client_bin",
            "parse_extraction_buffer",
        ),
        # The magnitude a 128-bit word pair carries, naming what a hand-packed
        # value entry holds.
        ("test_binary_extraction.py", "aletheia.client._ffi", "Magnitude"),
        # Decode-validation lockstep — exercises the private decoders
        # directly to assert they reject malformed core output (out-of-range
        # ids/bits, bad presence discriminator, trailing extraction bytes).
        (
            "test_dbc_decode_validation.py",
            "aletheia.client._client_bin",
            "parse_extraction_buffer",
        ),
        (
            "test_dbc_decode_validation.py",
            "aletheia.client._helpers.dbc_normalize",
            "normalize_dbc",
        ),
        (
            "test_dbc_decode_validation.py",
            "aletheia.client._helpers.dbc_normalize",
            "normalize_signal",
        ),
        # Rational-helper conversions — kept internal because the public
        # API takes ``Fraction`` directly; the helpers convert wire rationals
        # for the decode paths and don't need to be called from user code.
        # _helpers.py was split into a package; the test paths below pin
        # to the new submodule layout.
        # The rational reader every reply place is read with, held to its
        # shapes and fed every numerator and denominator.
        ("test_property_hypothesis.py", "aletheia.client._helpers.reply_shape", "ReplyPath"),
        ("test_property_hypothesis.py", "aletheia.client._helpers.reply_shape", "read_rational"),
        (
            "test_property_hypothesis.py",
            "aletheia.client._helpers.json_codec",
            "parse_values_list",
        ),
        # The properties Go and C++ hold of the response reader and the CAN ID check.
        ("test_property_hypothesis.py", "aletheia.client._ffi", "parse_json_object"),
        ("test_property_hypothesis.py", "aletheia.client._ffi", "KernelResponse"),
        ("test_property_hypothesis.py", "aletheia.client._types", "validate_can_id"),
        # The kernel-row tests (the JSON grammar, the DBC character set, the
        # property signals) hand the kernel a hand-built command through one
        # helper and read the reply through the binding's own reader, so a
        # reply the kernel escapes is shown decoded by the code the client uses.
        ("_kernel_rows.py", "aletheia.client._ffi", "parse_json_object"),
        ("_kernel_rows.py", "aletheia.client._ffi", "KernelResponse"),
        # A refusal the forwarding stand-in logged is read by its code alone.
        ("_kernel_rows.py", "aletheia.client._refusal", "read_error_code"),
        # The command that loads a DBC is answered on the session the binary
        # entry then runs on, which the helper's fresh session is not.
        ("test_extraction_wire_range.py", "aletheia.client._ffi", "parse_json_object"),
        ("test_extraction_wire_range.py", "aletheia.client._ffi", "KernelResponse"),
        (
            "test_types_and_conditions.py",
            "aletheia.client._types",
            "validate_can_id",
        ),
        # DLC-to-bytes table is an internal encoding detail of the frame
        # builder; the test exercises the mapping directly to lock the
        # CAN-FD 9-15 code points. Not public API — user code goes through
        # ``AletheiaClient.send_frame``/``data_frame``.
        (
            "test_types_and_conditions.py",
            "aletheia.client._types",
            "bytes_to_dlc",
        ),
        (
            "test_types_and_conditions.py",
            "aletheia.client._types",
            "dlc_to_bytes",
        ),
        # Event-response parser — Client.log_event handler already covers
        # the happy path; this guards the error-response decoding branches
        # in isolation.
        (
            "test_unified_client_events_rts.py",
            "aletheia.client._response_parsers",
            "parse_event_response",
        ),
        # ``dump_json`` was promoted to ``aletheia.types``, so it's no
        # longer a private-import; whitelist entry removed.
        # Strict-contract guard for the shared error-response builder —
        # exercised directly because the surface-level tests all go through
        # ``parse_frame_response`` / ``parse_event_response`` and only hit
        # the happy path; this catches malformed-dict regressions at the
        # helper level.
        (
            "test_response_parsers.py",
            "aletheia.client._response_parsers",
            "build_error_response",
        ),
        # Strict-contract guard for the end-of-stream warning parser —
        # exercised directly because end_stream's real-FFI tests only ever
        # see well-formed kernel output; this catches the validate-not-cast
        # of property_index on malformed/missing wire values.
        (
            "test_response_parsers.py",
            "aletheia.client._response_parsers",
            "parse_complete_warnings",
        ),
        # The bound-refusal lift: the real kernel only ever sends a whole,
        # well-typed envelope, so the degrade branches (a non-string field or
        # message, a malformed triple) are reachable only by calling it directly.
        (
            "test_response_parsers.py",
            "aletheia.client._response_parsers",
            "raise_if_input_bound_exceeded",
        ),
        # Each reader refuses a reply missing a key the kernel always writes;
        # the real kernel never sends one, so only a direct call reaches it.
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "build_error_response",
        ),
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "entry_reason",
        ),
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "parse_frame_response",
        ),
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "parse_complete_warnings",
        ),
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "parse_finalization_results",
        ),
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "parse_parsed_dbc_response",
        ),
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "raise_if_dbc_validation_failed",
        ),
        (
            "test_response_parsers_reply_shape.py",
            "aletheia.client._response_parsers",
            "raise_if_text_roundtrip_failed",
        ),
        # Pre-__enter__ send-frame stub — a defensive raise shadowed by
        # send_frame's own _state guard, so a direct call is the only way to
        # exercise (and mutation-test) it.
        (
            "test_client_lifecycle.py",
            "aletheia.client._client",
            "send_frame_unbound",
        ),
        # ``FractionJSONEncoder`` was promoted to ``aletheia.types``, so
        # it's no longer a private-import; whitelist entry removed.
        # Enrichment helpers — pure functions used by the client to attach
        # ``enrichment`` metadata to violation results; kept internal because
        # they depend on ``_diags``/``_caches`` state that is client-owned.
        # Tested in isolation for per-helper semantics (signal extraction,
        # formula formatting, diagnostic assembly).
        (
            "test_enrichment.py",
            "aletheia.client._enrichment",
            "build_diagnostic",
        ),
        (
            "test_enrichment.py",
            "aletheia.client._enrichment",
            "collect_signals",
        ),
        (
            "test_enrichment.py",
            "aletheia.client._enrichment",
            "format_enriched_reason",
        ),
        (
            "test_enrichment.py",
            "aletheia.client._enrichment",
            "format_formula",
        ),
        # The renderer reads the library the runtime start opened; the test
        # holds that a render after a start goes there, with no backend.
        (
            "test_start_runtime.py",
            "aletheia.client._enrichment",
            "format_rational",
        ),
        # The shared formula's wire (docs/FORMULA_RENDERING.yaml) writes a
        # rational as a reply does; the rendering test reads it with the
        # reader the client reads replies with.
        ("test_enrichment.py", "aletheia.client._helpers.reply_shape", "ReplyPath"),
        ("test_enrichment.py", "aletheia.client._helpers.reply_shape", "read_rational"),
        # FFI loader security test exercises the ALETHEIA_LIB
        # world/group-writable rejection path directly.
        # ``find_ffi_library`` is binding-internal — public callers go
        # through ``AletheiaClient`` which calls the loader transitively; the
        # security check needs to be tested in isolation with monkeypatched
        # env vars and synthetic permission modes.
        ("test_ffi_loader_security.py", "aletheia.client._ffi", "find_ffi_library"),
        # Raw-FFI test for ``aletheia_parse_decimal`` (the decimal→rational
        # SSOT): it resolves the .so via ``find_ffi_library`` and calls the
        # symbol directly through ctypes, covering the shim's marshaling beneath
        # ``from_decimal``.
        ("test_parse_decimal_ffi.py", "aletheia.client._ffi", "find_ffi_library"),
        ("test_parse_decimal_ffi.py", "aletheia.client._ffi", "AletheiaDecimal"),
        ("test_parse_decimal_ffi.py", "aletheia.client._ffi", "AletheiaText"),
        ("test_parse_decimal_ffi.py", "aletheia.client._ffi", "open_library"),
        ("test_parse_decimal_ffi.py", "aletheia.client._helpers.rational", "decimal_value"),
        # A refusal's string is freed through the one wrapper that passes its
        # address as a pointer, and the address is named as one.
        ("test_parse_decimal_ffi.py", "aletheia.client._ffi", "KernelString"),
        ("test_parse_decimal_ffi.py", "aletheia.client._ffi", "free_kernel_string"),
        # The rational the decimal entry answers is read by one helper, held on
        # an out-parameter the kernel never writes (a sign byte past 1), which
        # no public path reaches, laid out by the helper the binding packs a
        # rational with.
        ("test_from_decimal.py", "aletheia.client._ffi", "AletheiaDecimal"),
        ("test_from_decimal.py", "aletheia.client._ffi", "wire_rational"),
        ("test_from_decimal.py", "aletheia.client._ffi", "SignByte"),
        ("test_from_decimal.py", "aletheia.client._helpers.rational", "decimal_value"),
        # The free entry's declaration and the wrapping of an address are read
        # without a call that could free a truncated pointer.
        ("test_kernel_string_free.py", "aletheia.client._ffi", "KernelString"),
        ("test_kernel_string_free.py", "aletheia.client._ffi", "configure_ffi_signatures"),
        ("test_kernel_string_free.py", "aletheia.client._ffi", "free_kernel_string"),
        # The fake library the free wrapper is handed stands for the typed view
        # of the library the loader returns.
        ("test_kernel_string_free.py", "aletheia.client._entries", "AletheiaLibrary"),
        # The packers every sent rational goes through are read back through
        # the structure's own fields, a layout no public path exposes.
        ("test_wire_rationals.py", "aletheia.client._ffi", "AletheiaRational"),
        ("test_wire_rationals.py", "aletheia.client._ffi", "SignByte"),
        ("test_wire_rationals.py", "aletheia.client._ffi", "Word"),
        ("test_wire_rationals.py", "aletheia.client._ffi", "wire_rational"),
        ("test_wire_rationals.py", "aletheia.client._ffi", "wire_rationals"),
        # Each reader of a kernel rational (a reply's dict, the decimal entry's
        # out-parameter, an extraction value) is held to checking kinds only,
        # on parts the kernel never writes, which no public path reaches.
        (
            "test_reader_drops_denominator_checks.py",
            "aletheia.client._client_bin",
            "parse_extraction_buffer",
        ),
        ("test_reader_drops_denominator_checks.py", "aletheia.client._ffi", "AletheiaDecimal"),
        ("test_reader_drops_denominator_checks.py", "aletheia.client._ffi", "AletheiaRational"),
        ("test_reader_drops_denominator_checks.py", "aletheia.client._ffi", "AletheiaUint128"),
        (
            "test_reader_drops_denominator_checks.py",
            "aletheia.client._helpers.rational",
            "decimal_value",
        ),
        (
            "test_reader_drops_denominator_checks.py",
            "aletheia.client._helpers.reply_shape",
            "ReplyPath",
        ),
        (
            "test_reader_drops_denominator_checks.py",
            "aletheia.client._helpers.reply_shape",
            "read_rational",
        ),
        # Demo-script gate: runs every examples/demo/*.py as a subprocess and
        # resolves the .so the same way the binding does, passing it through as
        # ALETHEIA_LIB — the public surface is ``AletheiaClient`` (which the demos
        # use); the gate itself needs the resolver to locate the freshly built .so.
        ("test_demo_scripts.py", "aletheia.client._ffi", "find_ffi_library"),
        # CAN-FD BRS / ESI encoding helper.  ``encode_maybe_bool`` mirrors
        # the Haskell shim's ``mkMaybeBool`` and is exercised directly to
        # lock the (present, value) byte pair convention against the C ABI;
        # user code goes through ``send_frame(brs=…, esi=…)`` which calls
        # this transitively.
        ("test_canfd_brs_esi.py", "aletheia.client._types", "encode_maybe_bool"),
        # Outbound float-principle wire-guard (the reject_inexact SSOT). A direct
        # contract test pins behaviour the public-API boundary tests cannot assert
        # precisely: a float and a bool are both rejected at a rational field.
        # Internal — user code uses Fraction / from_decimal at the value API,
        # never this guard directly.
        (
            "test_reject_floats.py",
            "aletheia.client._helpers.rational",
            "reject_inexact",
        ),
        # The formula-tree walker behind set_properties' float guard. Tested
        # directly so each branch (every predicate rational field, operator
        # descent, list operand, the timebound integer fall-through) is pinned for
        # mutation coverage the public-API set_properties tests cannot reach.
        (
            "test_reject_floats.py",
            "aletheia.client._client",
            "reject_formula_inexact",
        ),
        # The stability harness's ctypes_handles gate reads RTSState.refcount;
        # the leak test raises it as a cycle that never releases would.
        ("test_stability_harness.py", "aletheia.client._ffi", "RTSState"),
        # The override variable and the FFI-lib locator: RTS-init implementation
        # detail, private by design like the peer bindings' mirrors; the
        # containment tests reach through to set the override and to skip when
        # the .so is absent.
        ("test_rts_heap_cap.py", "aletheia.client._ffi", "RTS_OVERRIDE_ENV"),
        ("test_rts_heap_cap.py", "aletheia.client._ffi", "find_ffi_library"),
        # A long literal is a raw command no typed method sends, so its child's
        # reply is read through the reader and the bound-refusal lift the typed
        # commands use; the locator skips the test when the .so is absent, and
        # the override variable is removed from the child's environment.
        ("test_literal_bound.py", "aletheia.client._ffi", "find_ffi_library"),
        ("test_literal_bound.py", "aletheia.client._ffi", "RTS_OVERRIDE_ENV"),
        ("test_literal_bound.py", "aletheia.client._ffi", "KernelResponse"),
        ("test_literal_bound.py", "aletheia.client._ffi", "parse_json_object"),
        (
            "test_literal_bound.py",
            "aletheia.client._response_parsers",
            "raise_if_input_bound_exceeded",
        ),
        # The ctypes mirrors of the kernel's C structures: the layout test holds
        # them to haskell-shim/include/aletheia.h, and the entry tests call the kernel raw
        # with a NULL or undersized structure, or bytes no binding ever passes, and
        # read the JSON envelope a refusal comes back as.
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaBuffer"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaDecimal"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaRational"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaFrame"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaSignalValues"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaText"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaUint128"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaTimeBound"),
        ("test_ffi_abi_layout.py", "aletheia.client._ffi", "AletheiaPropertyCheck"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaBuffer"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaDecimal"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaFrame"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaSignalValues"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaText"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaRational"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaTimeBound"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "AletheiaPropertyCheck"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "wire_rational"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "open_library"),
        # A stand-in opened by name is held as the typed view the loader returns.
        ("test_ffi_struct_entries.py", "aletheia.client._entries", "AletheiaLibrary"),
        # The NULL test calls each entry through the typed view, its arguments
        # typed as the view takes them and a status as the view answers it.
        ("test_ffi_struct_entries.py", "aletheia.client._entries", "Reference"),
        ("test_ffi_struct_entries.py", "aletheia.client._entries", "StatusByte"),
        # The typed view of the entries, held to the signatures the loader sets,
        # and the reading of a status byte it names.
        ("test_ffi_entries_view.py", "aletheia.client._entries", "AletheiaLibrary"),
        ("test_ffi_entries_view.py", "aletheia.client._entries", "EntryStatus"),
        ("test_ffi_entries_view.py", "aletheia.client._entries", "StatusByte"),
        ("test_ffi_entries_view.py", "aletheia.client._ffi", "find_ffi_library"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "find_ffi_library"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "KernelResponse"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "parse_json_object"),
        # Every string an entry answers is freed through the one wrapper that
        # passes its address as a pointer, and the address is named as one.
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "KernelString"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "free_kernel_string"),
        # The words of a rational the entries wrote, read back field by field.
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "Magnitude"),
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "uint128_value"),
        # The reader of a refused entry's envelope, which frees it once read.
        ("test_ffi_struct_entries.py", "aletheia.client._ffi", "take_error_envelope"),
        # The same reader, wrapped to keep the envelope the recording stand-in
        # answers: its code is no error code, so the entry's quote of its
        # arguments is read there, before the binding refuses the code.
        ("test_ffi_backend_stand_ins.py", "aletheia.client._ffi", "take_error_envelope"),
        # The recording stand-in is bound as the loader binds a library, and read
        # as the typed view of its entries with the ones it adds to keep its record.
        ("_stand_in.py", "aletheia.client._entries", "AletheiaLibrary"),
        ("_stand_in.py", "aletheia.client._entries", "SessionAddress"),
        # An entry reached by name is opened through the loader's own binding.
        ("_c_entries.py", "aletheia.client._ffi", "configure_ffi_signatures"),
        ("test_start_runtime.py", "aletheia.client._ffi", "take_error_envelope"),
        # The runtime's command-line builder, read as a table as the peer
        # bindings' tests read theirs, and the override type it takes.
        ("test_start_runtime.py", "aletheia.client._ffi", "rts_arguments"),
        ("test_start_runtime.py", "aletheia.client._ffi", "RuntimeOverride"),
        # The binding's ABI version, which the version test holds to the header's.
        ("test_ffi_abi_version.py", "aletheia.client._ffi", "ABI_VERSION"),
        # The one decoder of a failed entry's envelope, fed an envelope no
        # kernel answers (no ``status``) to hold that it refuses it.
        ("test_entry_refusal.py", "aletheia.client._refusal", "raise_entry_refusal"),
        # The DBC reader, fed a DBC reply broken at one place per row.
        ("test_dbc_reply_refusals.py", "aletheia.client._helpers.dbc_normalize", "normalize_dbc"),
        # The reply parsers, each fed every broken copy of a real reply directly.
        (
            "test_reply_places_refused_where_broken.py",
            "aletheia.client._response_parsers",
            "build_error_response",
        ),
        (
            "test_reply_places_refused_where_broken.py",
            "aletheia.client._response_parsers",
            "parse_complete_warnings",
        ),
        (
            "test_reply_places_refused_where_broken.py",
            "aletheia.client._response_parsers",
            "parse_finalization_results",
        ),
        (
            "test_reply_places_refused_where_broken.py",
            "aletheia.client._response_parsers",
            "parse_frame_response",
        ),
        (
            "test_reply_places_refused_where_broken.py",
            "aletheia.client._response_parsers",
            "parse_parsed_dbc_response",
        ),
        # The one form every reply reader's refusal is built in, held on its own
        # for the kinds, quoting and paths the readers rest on.
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "A_RATIONAL"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "Arrival"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "Expectation"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "JSONKind"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "OBJECT"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "REPLY_ROOT"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "ReplyFields"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "ReplyPath"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "STRING"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "at"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "came"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "came_as"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "came_word"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "field_member"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "field_word"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "json_kind"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "read_rational"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "reply_refusal"),
        ("test_reply_shape.py", "aletheia.client._helpers.reply_shape", "words"),
    )
)


def _collect_private_imports() -> list[PrivateImport]:
    """Return every ``from aletheia.client._X import Y`` in tests/, helpers included."""
    found: list[PrivateImport] = []
    for test_file in _TESTS_DIR.glob("*.py"):
        source = test_file.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for node in ast.walk(tree):
            if not isinstance(node, ast.ImportFrom):
                continue
            module = node.module or ""
            if not module.startswith("aletheia.client._"):
                continue
            found.extend(PrivateImport(test_file.name, module, alias.name) for alias in node.names)
    return found


def test_private_imports_are_whitelisted() -> None:
    """Each reach-through into ``aletheia.client._*`` is declared."""
    actual = set(_collect_private_imports())
    undeclared = actual - _ALLOWED
    assert not undeclared, (
        "Test files import from ``aletheia.client._*`` private modules "
        + "without being declared in the whitelist:\n  "
        + "\n  ".join(
            f"{i.test_file}: from {i.module} import {i.symbol}" for i in sorted(undeclared)
        )
        + "\n\nPromote the symbol to a public API path, or add the triple "
        + "to ``_ALLOWED`` in this test with a one-line justification."
    )


def test_whitelist_has_no_stale_entries() -> None:
    """Every whitelist entry corresponds to an actual import."""
    actual = set(_collect_private_imports())
    stale = _ALLOWED - actual
    assert not stale, (
        "Whitelist declares private imports that no test file uses any "
        + "more — remove them:\n  "
        + "\n  ".join(f"{i.test_file}: from {i.module} import {i.symbol}" for i in sorted(stale))
    )


def test_client_package_exposes_no_public_reexports() -> None:
    """``aletheia.client`` is internal — it must expose no public names.

    The top-level ``aletheia`` package is the single canonical public
    surface. A non-underscore name re-appearing on ``aletheia.client``
    (or an ``__all__`` declaration) would silently re-introduce the dual
    import path retired when the client sub-package was demoted to internal
    plumbing — defeating the goal that every client name has exactly one
    public import path.
    """
    public = sorted(name for name in vars(aletheia.client) if not name.startswith("_"))
    assert not public, (
        "aletheia.client must not expose public re-exports — import the client "
        + "surface from the top-level ``aletheia`` package instead. Found: "
        + ", ".join(public)
    )
    assert not hasattr(aletheia.client, "__all__"), (
        "aletheia.client must not declare ``__all__``: it is internal "
        + "implementation detail; the public surface lives in ``aletheia.__all__``."
    )
