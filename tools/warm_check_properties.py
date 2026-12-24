# SPDX-FileCopyrightText: 2025 Nicolas Pelletier
# SPDX-License-Identifier: BSD-2-Clause
"""Warm-process check-properties: all proof modules in ONE agda process.

Type-check every proof-only module in ONE `agda --interaction-json` process —
stdlib + shared deps load once — instead of N separate `agda Module.agda`
invocations, each of which pays agda startup + stdlib interface reload (~14s
measured) even on a fully-warm cache.

Equivalence to batch `agda Module.agda` (verified before adopting this):
  * Cmd_load runs the FULL type-checker — a proof-obligation failure (not just a
    scope error) yields Status{checked:false} (tested: `1 ≡ 2` by `refl`).
  * Cmd_load WRITES `.agdai` (tested: delete an interface, load, it reappears),
    so downstream `build` / `check-fidelity` reuse the warm interfaces.
  * Warning behaviour matches: neither mode passes `--werror`.

Exit 0 iff every module reached Status{checked:true}; non-zero (listing the
failures) otherwise.  The module list is passed as argv by the Shakefile's
`proofModules` value (single source of truth — see the `check-properties` target).

Run as a script so the script's own directory is on sys.path for the sibling
`tools._warm` import (the shared warm-Agda process).
"""

from __future__ import annotations

import sys
import time

from tools._agda_lock import agda_tree_lock
from tools._common import emit
from tools._warm import SRC, WarmAgda


def main() -> int:
    """Type-check every proof module given as argv in one warm agda process.

    Exit 0 iff all reach Status{checked:true}; else 1, listing the failures.
    """
    mods = sys.argv[1:]
    if not mods:
        _ = sys.stderr.write("usage: python -m tools.warm_check_properties <Module.agda> ...\n")
        return 2

    t0 = time.time()
    failures: list[tuple[str, str]] = []
    with agda_tree_lock(), WarmAgda() as agda:
        for i, mod in enumerate(mods, 1):
            t = time.time()
            result = agda.load(str(SRC / mod))
            ok = result.ok
            if not ok:
                failures.append((mod, result.error))
            status = "OK  " if ok else "FAIL"
            emit(f"[{i:2d}/{len(mods)}] {time.time() - t:5.1f}s {status} {mod}")
            sys.stdout.flush()

    elapsed = time.time() - t0
    if failures:
        _ = sys.stderr.write(
            f"\ncheck-properties: FAILED {len(failures)}/{len(mods)} " + f"in {elapsed:.0f}s:\n",
        )
        # The reason travels with the failure: a module listed without agda's
        # own message leaves a red gate that says nothing about what to fix.
        for mod, error in failures:
            _ = sys.stderr.write(f"  {mod}\n")
            for line in (error or "(agda reported no error text)").rstrip().split("\n"):
                _ = sys.stderr.write(f"    {line}\n")
        return 1
    emit(f"\nAll {len(mods)} proof modules type-checked in {elapsed:.0f}s " + "(one warm process).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
