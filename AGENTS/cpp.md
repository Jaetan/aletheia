## C++ (34 categories)

Scope: ALL source files, headers, and test files in `cpp/`.

**Tooling gates (hard requirements):**
- `clang-format --dry-run -Werror` must produce **zero violations** on all source files.
- `clang-tidy -p build-tidy` must produce **zero errors and zero warnings** on all source files.
- **Adding any suppression annotation** (`NOLINT`, `NOLINTNEXTLINE`, `NOLINTBEGIN/END`) **requires user approval**. Propose the annotation with justification; do not add it without explicit permission.
- `python -m tools.check_cpp_index_loops` must pass: every counting loop under `cpp/`, spelled `for`, `while` or `do`/`while`, is named in `docs/CPP_INDEX_LOOPS.yaml`, and no row there names a loop the tree no longer holds. The record is a ratchet over cat 27, so it only shrinks: a row leaves it by the change that rewrites its loop as a range, and **adding a row requires user approval**, on the same footing as a suppression annotation.
- `python -m tools.check_cpp_ast` must pass. It holds the rules matched on the AST, reading each translation unit of the lint tree's compile database (`cpp/build-tidy`, configured and never built) once for all of them, so it runs after the configure that writes it. Every declaration under `cpp/` whose initializer already fixes its type is written `auto`, or is named in `docs/CPP_RESTATED_TYPES.yaml`, and no row there names a declaration the tree no longer holds: the record is a ratchet over cat 34, so it only shrinks, a row leaving it by the change that deduces its type, and **adding a row requires user approval**, on the same footing as a suppression annotation. And the library reads no state a check has ruled out but in its checked form (cat 24).
- `python -m tools.check_cpp_layout` and the C++ layout test (`layout_tests`) must pass. `docs/CPP_LAYOUT.yaml` records the size and alignment of every class, struct, enum and type alias the public headers declare at namespace scope, outside `detail` and not a template, with the `SOVERSION` the shared library `libaletheia-cpp` is installed under. A program linked against that library holds those types by value, so a change to any row is a change every such program is rebuilt for: it bumps `SOVERSION` in `cpp/CMakeLists.txt`, carries the breaking mark on its subject (the `PR title` check refuses a changed record without it), and re-takes the rows from the layout test's output. A break the record cannot see (a virtual function added, a signature or an enumerator's value changed) bumps `SOVERSION` on its own, under the same mark; the version never falls. The gate holds the roster to the headers, the record's version to CMake's and to a rise wherever the rows moved, and `cpp/tests/layout_roster.inc` to the roster it derives; the test holds the figures to the compiler.
- `python -m tools.check_cpp_const_locals` must pass. `misc-const-correctness` passes over a local whose type is named through a using-declaration, one a lambda captures by reference, and one handed to a library template that binds a non-const reference (`std::format`, Catch2's assertion macros), so this gate asks the compiler: every non-const value local of the units its tree's compile database names (`cpp/build-locals`, configured and never built; not a parameter, a reference or a pointer, and not one declared without a spelled type, an init-capture or a macro's expansion) is declared const in an overlaid copy of its file and the unit syntax-checked, and one that compiles is refused unless it is moved from, returned or thrown with an implicit move, or is a JSON document read through `operator[]`; `operator[]` on a const JSON document is refused as well, undefined on a missing key where `at()` throws. An exemption is a row of `docs/CPP_CONST_LOCALS.yaml`, a ratchet over cat 5 that only shrinks, and **adding a row requires user approval**, on the same footing as a suppression annotation.

### Hygiene/Style (6)

1. **Naming consistency** -- matches .clang-tidy conventions across all files
2. **Formatting** -- .clang-format compliance
3. **Include hygiene** -- minimal includes, no implementation details leaking into public headers
4. **Dead code** -- no unused types, functions, or includes
5. **const-correctness** -- const where possible, no unnecessary mutability; every qualifier follows what it qualifies (east const: `auto const`, `T const&`, `auto const*`), held in the sources by the clang-format step (`QualifierAlignment: Right` in `cpp/.clang-format`), and a const-qualified `auto` is `auto const`, never `const auto`, in the C++ examples of the documentation and of comments too, held by `tools/check_cpp_fence_const_auto.py`; `tools/check_cpp_const_locals.py` (Tooling gates above) holds the locals `misc-const-correctness` passes over
6. **Comment quality** -- explains "why" not "what"; no stale comments

### Type & Safety (4)

7. **Strong type coverage** -- no raw int/double/string where a domain type exists
8. **Ownership & RAII** -- unique_ptr, move semantics, no raw owning pointers, no double-free
9. **Memory safety** -- no dangling references, no use-after-move, no buffer overflows
10. **Thread safety** -- per-instance isolation correct, documented, and tested

### Correctness (4)

11. **Serialization fidelity** -- JSON output matches the Agda protocol exactly (field names, types, structure)
12. **Parsing robustness** -- handles all response variants, rational formats, error paths; no silent data loss. **Response-status exhaustiveness**: response parsers that switch on status strings must account for all statuses the Agda core can produce for the operations they serve. A parser used by multiple client methods (e.g., `parse_success` serving both `parse_dbc` and `send_error`) must accept the union of all valid statuses across those methods. When a parser serves operations with different valid statuses, document the accepted set in a comment. Worked example: `parse_success` only accepted `"success"` but `send_error`/`send_remote` receive `"ack"` from the real FFI — latent bug fixed 2026-04-10 by adding `"ack"` acceptance
13. **FFI lifecycle** -- dlopen/hs_init/close ordering correct, null checks, string ownership
14. **Test adequacy** -- sub-checks:
    - (a) **Baseline coverage**: public API, edge cases, negative paths, concurrency.
    - (b) **Mock fidelity**: for every `IBackend` virtual method, verify the default implementation and `MockBackend` produce responses with the same status strings, field set, and schema as the real `FfiBackend`. A default that returns `"success"` where the real FFI returns `"ack"` creates latent bugs where tests pass but production fails.
    - (c) **Cross-binding mock agreement**: all four binding mocks (Python canned responses, C++ `IBackend` defaults + `MockBackend`, Go `MockBackend`, Rust `MockBackend`) must agree for the same operation.
    - (d) **Real-vs-mock divergence testing**: for operations where the mock/default response differs from the real FFI, there must be a test that exercises the real FFI format. If integration tests (real `.so`) are not available, update the default to match and add a comment documenting what the real FFI returns. A default chosen for convenience (e.g., `"success"` because `parse_success` already works) rather than fidelity is a finding. Worked example: `IBackend::send_error_binary` / `send_remote_binary` defaults returned `"success"` while real FFI returns `"ack"` — fixed 2026-04-10.
    - (e) **Regression test discipline**: every bug fix must be accompanied by a test that fails without the fix and passes with it. A fix landed without a guarding test re-opens the regression surface the next time the file is refactored.
    - (f) **Test isolation**: every Catch2 suite takes its cases in an order of its own each run, `--order rand` added by `aletheia_add_catch_test`, through which `cpp/CMakeLists.txt` registers every suite, and Catch2 printing the seed it drew; `tools/check_tests_alone.py --binding cpp` runs each case alone, in a process of its own, where a branch moves `cpp/`. Order-dependent flakes (shared tempdirs, static-init ordering surprises, `std::thread` leaks across cases, libaletheia-ffi state retained between cases) are findings. Each test fixture must clean up via RAII; static globals modified during a test must be restored via scope-exit guard. A test reads no physical time and starts no thread: the clock or the scheduler is injected and driven (AGENTS.md § Universal Rules, held by `tools/check_test_determinism.py`).
    - (g) **Mutation testing**: a Mull pass over the sources `docs/MUTATION_BENCH.yaml` lists, with the mutator set and the held-out paths `cpp/mull.yml` names — every surviving mutant is a finding, and the target is none (AGENTS.md § Universal Rules). A survivor is killed by a test, or the code it sits in is removed or restructured so a test sees the change; a survivor is never justified beside it in a comment. What survives at the baseline is the ledger in that file, which the lane holds a sweep to, row by row. Mutation testing runs as a separate CI lane (cost is high) — once per PR is sufficient.

### Architecture (4)

15. **API surface** -- minimal, consistent, hard to misuse (pit of success)
16. **Encapsulation** -- detail/ stays private, public headers don't expose nlohmann or implementation
17. **Extensibility** -- adding new predicates, new commands doesn't break existing API
18. **Build system** -- correct dependencies, no unnecessary exports to consumers

### Specification/Design (4)

19. **Domain model fidelity** -- do the types and abstractions faithfully represent the CAN/DBC/LTL domain? Are there gaps?
20. **Design coherence** -- are the right things grouped together? Are abstractions justified or gratuitous? Is coupling minimized?
21. **Use-case coverage** -- does the API serve its intended users well? Are there missing capabilities or workflows harder than they should be?
22. **Cross-layer alignment** -- does the C++ binding correctly mirror the Agda core's semantics? All bindings (Python, C++, Go, Rust) must have identical behavior -- any divergence is a finding. **Response contract audit**: for every client method, trace the response lifecycle: (a) what status strings can the Agda core return for this operation? (b) does the binding's parser accept all of them? (c) does the client method actually call the parser? A parser that accepts `"success"` but not `"ack"` for an operation where the Agda core returns `"ack"` is a finding. **Concrete cross-binding comparison**: for each of the 13 `IBackend` virtual methods, compare: (1) what the Python client does with the response, (2) what the C++ client does, (3) what the Go client does, (4) what the Rust client does. Any behavioral divergence is a finding. Python is the reference implementation

### Runtime Safety (3)

23. **Exception safety & `noexcept` discipline** -- move constructors/assignment must be `noexcept` for STL container efficiency (vector reallocation picks copy over throwing-move), destructors must not throw during stack unwinding, exceptions must not cross the FFI boundary (would unwind through Haskell RTS frames), basic/strong/nothrow guarantees documented on public APIs, `throw;` vs `throw e;` distinction respected, destructor exception guards (`try`/`catch` around logging in destructors).
24. **Undefined behavior hazards** -- signed integer overflow (prefer unsigned or `__builtin_add_overflow` at boundaries), strict-aliasing violations (prefer `std::bit_cast`), unaligned loads on primitive types, lifetime-extended temporaries bound to `auto&&`, dangling references returned from functions, uninitialized reads, `reinterpret_cast` through non-matching types, pointer arithmetic outside array bounds, a hand-written loop bound whose off-by-one reads past a container or a span (cat 27, "no index where a range will do": the standard library checks a subscript or a `subspan` only where its assertions are compiled in, which this project's optimised build leaves out), and a read of a state a check has just ruled out, which is written in its checked form: an optional's or an expected's value with `value()`, a subscript, a front or a back with `at()`, a string view's narrowing with `substr()`, an expected's error with `detail::error_of` and a span's slice with `detail::subspan_at` (`cpp/include/aletheia/detail/checked.hpp`), so a check that stops firing throws on every build instead of reading memory the program does not own; `tools/check_cpp_checked_reads.py` refuses the unchecked form of each in the library.
25. **Data race & memory order discipline** -- `std::atomic` memory order choice justified (no gratuitous `seq_cst`, no unsound `relaxed`), lock hierarchy / acquisition order documented, no lock held across FFI call that could re-enter through Haskell, `std::mutex` vs `std::shared_mutex` choice justified, condition variable wake-ups with no notification behind them handled via predicate loops, no plain reads/writes on shared non-atomic data without a lock.

### Performance & Runtime Discipline (2)

26. **Hot-path performance** -- unnecessary copies (`const T&` vs `T` on params, missing `std::move` on rvalues, copy-on-return killing NRVO), heap allocation in tight loops (prefer `std::array`/small-buffer types), `std::shared_ptr` where `std::unique_ptr` suffices, `std::function` indirection where templates fit, repeated `.find()` + `.insert()` pairs that should be `.try_emplace()`, small-string optimisation misses, `std::vector<bool>` surprises. **Long-run stability**: a stability benchmark of ≥ 1M frames must not exceed the proven O(1) per-frame bound (no unbounded cache growth, no arena fragmentation that slows allocation over time, no leaked `std::thread`). Per-frame throughput must stay within the variance band of the short-run benchmark. A run that degrades over time is a hot-path finding even if the short bench passes. **Long-run resource leakage sub-checks**: the stability bench gates on exact counts only: (a) FD count: the `/proc/self/fd` entries whose target is not `anon_inode:`, as every binding's harness counts them; (b) `std::thread` lifecycle — every constructed thread joined or detached deliberately, no `std::async` chain that accumulates a `std::future` queue, no detached-thread escape; (c) the kernel's allocated bytes, the same in every measured cycle. It reports RSS (`/proc/self/status` `VmRSS`) and the `malloc_info` total beside them, deciding nothing, since both move with when the collectors run. Drift on any gated sub-check is a finding.
27. **Standard library idiomatic usage** -- C++23 features used where appropriate (`std::expected`, `std::print`, ranges, `std::byteswap`, `std::span`), `std::string_view` lifetime hazards (no views of temporaries), `std::optional` vs pointer for optional references, `std::from_chars` vs locale-dependent `strtod`/`stoi`, `std::format` vs iostream for non-log output, `std::span<const std::byte>` over `(const uint8_t*, size_t)` pairs. **No index where a range will do**: a loop that counts an index and subscripts with it states its own bound, and a bound written by hand can be written wrong, where the same traversal expressed as a range is bounded by the range itself. Prefer a range-based `for`; where the plain form does not fit, use the view that names the shape rather than falling back to a counter -- `std::views::enumerate` where the body needs the position as a value, `std::views::zip` where two sequences advance together, `std::views::slide` for a sliding window, `std::views::chunk` for fixed-stride records inside a buffer, `std::views::iota` for a numeric domain with no container behind it. An index that survives this is loop-local by construction: `enumerate` hands the position to the body each iteration, instead of the loop carrying a counter that a separate bound expression has to agree with. A genuine cursor, one that consumes a variable number of elements per step, keeps its state and consumes from the front of a `std::span` rather than comparing a counter against a length. The rule is about the loop, not its keyword: a `while` or a `do`/`while` stepping an index it tests is the same defect as the `for`, and moving the step into the body hides it from the header without changing what it is. **A count with no position is not a loop.** A body that runs a fixed number of times and reads no position has nothing for `enumerate` to hand over and no second sequence for `zip`, only a count, and it is written `std::ranges::for_each(std::views::repeat(0, n), [&](auto) { ... })`, whose unnamed lambda parameter costs no annotation. A range-for over the same view has to name a variable the body never reads, which the lint gate refuses as a dead store and `WarningsAsErrors` makes fatal; naming it `_` escapes the compiler's own `-Wunused-variable` and not the analyzer, and `[[maybe_unused]]` names a variable in order to say to ignore it. Ask before either whether the repetition is a value: a body that appends the same thing each time is `s.append(n, c)` or `v.insert(v.end(), n, c)`, with no loop and no lambda. And `repeat`'s bound is a precondition rather than a condition, so a negative count iterates without end where the counting loop it replaces ran zero times, which is why a count read from outside the program is refused before it reaches the view. Worked example: the boundary mutants of five hand-written bounds in the decoders and loaders each read one element past the end, and every one was killed only by a libstdc++ container assertion, which is compiled in at the mutation build's optimisation level and out of the shipped build; three of the five had an identically shaped sibling loop in the same file whose mutant a wider fixture happened to catch, so which of them was guarded was coincidence. `modernize-loop-convert` does not cover this: it rewrites a loop only where the index does nothing but subscript one container, which is the case where no bound is written by hand, so the check is silent on exactly the loops that can be wrong. `tools/check_cpp_index_loops.py` covers them instead, ratcheting against `docs/CPP_INDEX_LOOPS.yaml`; it reads a loop's body as well as its header, so a scan stepping its index by a variable amount counts wherever the step is written, while a `getline` loop, a find-driven cursor and a read drain do not; and it reads all three loop spellings, since a gate that knew only `for` would be passed by rewriting the header.

### Security & I/O (2)

28. **Security / input sanitisation at FFI boundary** -- bounds checks on all size/length fields from callers, integer overflow on `size_t` arithmetic (`n * sizeof(T)` can wrap), null pointer checks on all input pointers including return values from `dlsym`, validation of DLC/frame-length fields before indexing, no trust of structure layout across the ABI, defensive handling of caller-owned strings. **Adversarial-input bounds at the FFI entry**: every input from the FFI side (`dlsym`'d return values, payload pointers from `process_json_line`, length fields from `process_frame_direct`, response strings, response payloads) must be bounds-checked against a documented maximum from `docs/architecture/PROTOCOL.md` § Limits before use — the Agda kernel checks bounds first (definitive), but the binding short-circuits oversized inputs at the FFI entry to avoid copying a payload that will be rejected. Overflow throws `aletheia::InputBoundExceededError` (or returns `std::unexpected<…>` where the API uses `std::expected`), never reads past the buffer, never relies on UB caught by an ASan run that is not in the standard CI lane. See Universal Rules → "Adversarial-input bounds at parser surfaces".
29. **File I/O & encoding** -- `std::ifstream`/`std::ofstream` opened in correct mode (binary for payloads, text for DBC/YAML), stream state checked after every read (`good()`/`fail()`), `std::locale::global` never mutated, locale-independent parsing for numbers, `std::filesystem::path` instead of string concatenation, explicit handling of multi-byte UTF-8 in DBC strings.

### Observability & Diagnostics (1)

30. **Logging discipline** -- `Logger` class usage matches Go `slog`, Python, and Rust parity (the shared event set — count in `docs/LOG_EVENTS.yaml` — same field names), lazy formatting (no string construction unless logger present), log level discipline (DEBUG/INFO/WARN/ERROR matches actual severity), `std::println(stderr, ...)` reserved for documented startup warnings (rts_cores mismatch), no `std::cout`/`std::cerr` in library code outside documented warning paths, no eager concatenation in disabled log calls.

### Build & Packaging (2)

31. **ABI & compiler portability** -- targets **Clang 23 on Linux only** ([the supported toolchain](../docs/development/BUILDING.md#toolchain-support-policy)); any `__attribute__`/`[[gnu::...]]` extension or compiler builtin must be available under Clang 23; public headers use only C++23 features the toolchain's libstdc++/libc++ provides (`<expected>`, `<format>`); no reliance on undocumented layout of `std::` types; anonymous namespaces only in `.cpp` files, never in headers (ODR violations).
32. **Build reproducibility & CMake hygiene** -- `target_include_directories` uses `BUILD_INTERFACE`/`INSTALL_INTERFACE` correctly, no absolute paths baked into binaries, `__DATE__`/`__TIME__` not used, `target_link_libraries` scope (`PRIVATE`/`PUBLIC`/`INTERFACE`) intentional with no leaky `PUBLIC` on implementation-only deps, ctest targets isolated from each other (no shared temp files), FetchContent pinned to exact commits not floating branches, no global `add_definitions`.

### Dynamic Correctness Analysis (1)

33. **Dynamic correctness analysis (sanitizers, fuzzers, property-based, cross-binding integration)** -- four sub-lanes that each cover correctness surfaces unit tests cannot reach:
    - (a) **Sanitizer build matrix**: a separate CI lane builds with `-fsanitize=address,undefined` (ASan + UBSan) and runs the full ctest battery green; this is the standing UB gate that the regular Release build cannot replace. Add MSan if achievable on cgo-style boundaries; if the GHC RTS interferes with the sanitizer's instrumentation, document the gap in `docs/architecture/CGO_NOTES.md` rather than dismissing it. The ASan/UBSan lane catches lifetime, aliasing, and signed-overflow bugs that survive every other gate.
    - (b) **libFuzzer harnesses**: one fuzz target per binding-side parser (`fuzz_parse_response`, `fuzz_decode_binary_frame`, `fuzz_parse_dbc_json`, `fuzz_parse_rational_number`); seed corpus under `cpp/tests/fuzz/seed/<target>/`; CI runs each corpus as a 60s smoke plus a nightly extended lane (`-max_total_time=3600`). Fuzz targets compile under both Release and ASan to catch UB-on-fuzzed-input paths.
    - (c) **Property-based tests** via Catch2 generators (`GENERATE`, `GENERATE_REF`): round-trip properties for every wire-format encode/decode pair, parity invariants for `IBackend` defaults vs `FfiBackend` over generated inputs (the response field-set must agree). A binding-side data type without a round-trip property is a finding compounding cat 14 (b)/(c).
    - (d) **Cross-binding integration test**: mirror of Go cat 33d / Python cat 34d — one replay corpus across all three bindings produces identical sequences. Test lives at `cpp/tests/cross_binding_integration_tests.cpp`, opt-in via the same `cross_binding` build flag as the Go and Python entries so the three bindings exercise the same fixtures from one canonical corpus.

### Type Deduction (1)

34. **Deduce the type, do not restate it** -- a declaration whose initializer already fixes its type is written `auto`, in the const and pointer spellings cat 5 fixes: `auto const`, `auto*`, `auto const*`. A type written beside an initializer that already determines it states one fact twice, and the two halves drift: when the initializer's type changes the declaration goes on compiling, converting or narrowing at a line nobody edited. The rule reaches past initializers to any value that has to agree with another's type, which is deduced from that type, `decltype(bound){0}`, rather than spelled again beside it, so a counter and the bound it is compared against cannot come to be different types. Where the loop carries no position, cat 27's range vocabulary is better still: it leaves no counter to type. `modernize-use-auto` does not cover the class. It fires on a `new` expression, an explicit cast and an iterator declaration, which are the declarations whose written type cannot disagree with anything, and says nothing about one initialised from a call: the check covers what cannot be wrong and is silent on what can, which is the blind spot cat 27 records for `modernize-loop-convert` in another place. `tools/check_cpp_restated_types.py` covers them instead, ratcheting against `docs/CPP_RESTATED_TYPES.yaml`; it matches on the AST rather than on text, and reports a declaration only where `auto` would deduce the written type exactly, so acting on what it prints cannot change a type. The half it does not see is the value that has to agree with a bound rather than with an initializer, which stays with cat 27's own record.

    A declaration built from literals alone is outside the class rather than an exception to it: `constexpr int k_json_indent = 2` fixes the type by writing it, the literal's own type following its spelling, so deducing there moves the decision into a suffix. The exceptions proper are declarations inside the class that keep their written type, because the type is a decision deduction would erase:

    - **a wire-format width**: `const std::uint16_t name_len = load_le16(rest, 28)` says the field is two bytes because the format says so, the reader's return type being derived from the format and not the field from the reader. Under `auto` the format's contract is stated nowhere in the decoder.
    - **a narrowing or a widening that is itself the decision**: the central directory's entry size is declared `std::size_t` so that summing the name, extra and comment lengths cannot wrap, and it holds that guarantee after any one addend changes width.
    - **a declared type on a public interface**: a header's constant, a return type and a parameter type are the contract a consumer compiles against, not a deduction from a definition the consumer never reads.
    - **a site where the deduced type is the wrong one**: a proxy reference, `std::vector<bool>`'s or the spreadsheet cell accessor's, where the written type is what calls the proxy's conversion operator and `auto` would take the proxy and copy a reference to a temporary; a braced initializer whose deduction differs from the type declared; and anywhere a copy is wanted from an expression that deduces to a reference.

### Verification

~~~bash
cd cpp && cmake -B build && cmake --build build && ctest --test-dir build
cd cpp && ctest --test-dir build --schedule-random --output-on-failure
# The format gate lists tracked sources from the repository root, because two
# live outside cpp/, and names the style because nothing above them carries one.
git ls-files -z -- '*.cpp' '*.hpp' | xargs -0 -r clang-format-22 --style=file:cpp/.clang-format --dry-run --Werror
# The lint gate as the sweep runs it: the lint tree configured, never built,
# clang-tidy over cpp/src/, cpp/tests/ and cpp/benchmarks/ from cpp/, where it
# finds .clang-tidy, with run_ci's job count, then the checks reading that
# tree's database; and after them, on a tree of its own, the const-locals gate.
python/.venv/bin/python -m tools.run_ci --lanes cpp-lint,cpp-locals
# Cat 33 dynamic-analysis lanes:
cd cpp && cmake -B build-asan -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer" -DCMAKE_EXE_LINKER_FLAGS="-fsanitize=address,undefined" && cmake --build build-asan && ctest --test-dir build-asan
# The fuzz recipe is written once, in cpp/tests/fuzz/fuzz_parse_response.cpp,
# which the other three harnesses point at; a probe holds it to that. Read it
# there rather than copying it, because a second copy drifts from the flags.

cd cpp && cmake --build build --target cross_binding_integration_tests && ctest --test-dir build -R cross_binding
~~~

The `ctest` battery includes the doc-example harness
(`doc_example_tests`). It extracts every ```cpp fence from the documents
`k_doc_files` lists and from the `//` comments of the headers `k_header_files`
lists, wraps each in one of three shapes (a full `int main()`,
an `#include` block with declarations, or a body fragment under
`using namespace aletheia` with `client` and `backend` each opened at the
fragment's first evaluation of it, every use the fragment does not declare
itself, as clang's `-fsyntax-only` pass names them, calling the harness's
opener, the runtime down until then, and `ts`,
`can_id`, `dlc`, `data` and `frames` predeclared), compiles it with `${CMAKE_CXX_COMPILER}`
against `$<TARGET_FILE:aletheia-cpp>`, and runs it. That target is a shared
library, so the link carries an `-Wl,-rpath` to the directory holding it and
the fence can load it. A fragment naming the harness's `client` or `backend`
in an explicit lambda capture (`[&client]`) declares its own instead: the
opener's call cannot stand in a capture list, and the compile stops there
(`expected ',' or ']' in lambda capture list`). The C++ fences of a document
`k_path_docs` lists (the Tutorial's C++ path) are one program cut into
steps, joined in order, compiled
and run whole, and every fence of a document `k_whole_program_docs` lists (the
README) is also built as written, with nothing the harness adds, as a reader
builds it. Every program runs against the forwarding stand-in kernel and fails
unless the kernel refused exactly the codes a `<!-- refuses: <code> ... -->`
line directly above its fence names, as in the other three bindings; a result
a program keeps and never reads ends its run when it holds an error, a
binding's own refusal included, and one a statement drops fails to compile
(`-Werror=unused-result`). The companion structural gates refuse a C++ fence hidden behind
a suffixed info word (`cpp,x`, which a reader takes for C++ and the extractor
neither runs nor counts) and hold a collective fence floor; a fence that
cannot run opens with tildes, which the extractor does not read, as in the
other three bindings. `k_doc_files` in `cpp/tests/doc_example_tests.cpp` names
every tracked Markdown file carrying a C++ fence, less the ones `k_path_docs`
names, `k_header_files` every tracked C++ file whose comments carry one, and
two more structural gates hold the lists to the tree both ways, the
way the Python harness's list is held: a document that gains a C++ fence fails
the suite until it is listed, and a listed one that is untracked or carries
none fails it too. The harness skips itself when `libaletheia-ffi.so` is
missing (run `cabal run shake -- build` first); the structural gates need no
library.

---

