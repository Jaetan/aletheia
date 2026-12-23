<!--
SPDX-FileCopyrightText: 2025 Nicolas Pelletier
SPDX-License-Identifier: BSD-2-Clause
-->

# Branch & PR hygiene — server-side gate enforcement

> **Status: ENFORCED (2026-06-10).** `main` branch protection requires the
> `tools/run_ci.py (all gates)` check (`.github/workflows/pr-full-ci.yml`);
> merges are squash only, with linear history, and the ruleset has run
> green on real PRs. Required approving
> reviews are set to **0** — the green CI sweep is the gate.

## Goal

Guarantee that **no code lands on `main` without passing every gate** — as
*enforcement*, not convention.

## Why the current model doesn't guarantee that

Aletheia's CI is **local-first** (see [CI_LOCAL.md](CI_LOCAL.md)):

- The full always-on sweep — `tools/run_ci.py`, including the IWYU import gate
  (the `tools/iwyu.py --check --diff` and `--self-test` steps) — runs in the
  **pre-push hook** on the contributor's machine.
- GitHub Actions runs only `gha-checks.yml`: three narrow meta-checks
  (actionlint, action-pin policy, workflow-permissions) that need only Python.

The gap: a local Git hook is **bypassable** (`git push --no-verify`) and only
active if the contributor ran `tools/install_hooks.py`. So "all gates passed"
holds *by convention* (trusted contributors), not by server-side enforcement.
The merge decision lives on the contributor's machine, not GitHub's.

## The solution: a required PR check that runs the full sweep server-side

`git push --no-verify` only skips *local* hooks; it cannot skip a **required
status check**, because GitHub itself refuses to merge until that check is
green. Three pieces:

1. A `pull_request` (+ `push: main`) workflow that runs the **same**
   `tools/run_ci.py` — one source of truth, no duplicated gate logic.
2. **Branch protection** on `main`: require that check + "Do not allow
   bypassing" + block direct pushes (everything goes through a PR). This is a
   **repo-admin setting, not code** — and the load-bearing part: the workflow
   enforces nothing until the check is marked required.
3. Keep the local pre-push hook as the fast feedback loop; the PR check is the
   un-bypassable backstop.

**Cost:** the repo is **public**, so Actions minutes are free on standard
runners. Every job of every workflow ends within 25 minutes, with every cache
empty too, and names that limit (`python/tests/test_job_limits.py`): a job that
nears it is cut in more parts. A round with empty caches is longer than one
job, since each workflow's jobs wait for its preparation (below).

This also aligns with the gate-claim-integrity philosophy: the GHA run log is
falsifiable, server-side evidence the gates ran.

## Rollout order (important)

**Completed (2026-06-10).** `ci-speed` was merged first via an *advisory-green*
PR run; enforcement was then enabled so it gates all
*future* PRs. The steps below are retained as a record of the rollout that was
followed.

1. ✅ **Done** — the workflow (`.github/workflows/pr-full-ci.yml`) is committed.
   It is **advisory** (runs, reports, but does not block merges) until step 5.
2. **Push + iterate to green.** Push `ci-speed` and open a PR `ci-speed → main`;
   the `pull_request` trigger fires the sweep. Read the red, fix the toolchain
   setup, push again. You cannot test a GHA workflow without pushing it; expect
   the C++/LLVM lane to go red first (see footguns).
3. Once the **`tools/run_ci.py (all gates)` check is green on the `ci-speed`
   PR**, **merge it** (advisory — the check is not yet required). This lands the
   workflow + the `--iwyu-all` merge gate on `main`.
4. Verify the same workflow runs green on the `push: main` event from that merge.
5. *Then* flip the `main` ruleset's **Enforcement status** to **Enabled** (next
   section), so every subsequent PR is gated.

**Mutation testing → required (2026-06-20).** The `mutation testing` check (the
Python, Go, C++ and Rust drift gate in `pr-heavy-lanes.yml`, each binding's sweep
in parts that the `mutation merge` job merges) follows the same
advisory-green → required rollout. But because its heavy caches (Mull-from-source,
the build tree) only seed on `push: main`, adding it to the ruleset is gated on a
**cache-seeding proof**, not merely a green PR:

1. ✅ Merge the "cache + require the mutation lane" change (renames the job to
   `mutation testing`; adds the `push: [main]` trigger so the caches seed under the
   default branch). The check is not required yet.
2. Let the `push: main` runs finish and **save** the caches: `pr-heavy-lanes.yml`
   the Mull cache, `pr-full-ci.yml` the build tree (the one workflow that saves it).
3. Open a throwaway one-line PR from a **fresh branch** and confirm the mutation
   job's *"Build Mull-22 from source (cache miss)"* step shows **skipped (0s)** and
   the FFI `.so` build is a warm relink — i.e. fresh branches actually inherit the
   seeded caches (not just same-branch second-pushes).
4. *Only then* add **`mutation testing`** to the `main` ruleset's required checks.
   Flipping before step 3 risks a cold ~33-min run plus a from-source Mull build on
   a merge-blocking path, with no bypass (the bypass list is empty by design).

**Load scaling → required.** The `load scaling` check, the scaling leg of
`benchmark.yml`, fails when the bytes a binding's DBC load allocates outgrow
the doublings of its messages or of one number's digits
(`tools/benchmark_gate.py --bench scaling`). It runs on every pull request with
no path filter: each leg asks `tools/benchmark_scope.py` whether the diff can
move a measurement, and reports green without measuring when it cannot. Once
the pull request that adds it has reported it green, add **`load scaling`** to
the `main` ruleset's required checks, before that pull request merges.

**PR title → required.** The `PR title` check, `pr-title.yml`, holds a pull
request's title, the subject its squash commit lands with, to the closed
commit-subject vocabulary (`tools/check_pr_title.py`), refuses an internal scope
on a branch that changes what users get, and requires a CHANGELOG edit exactly
when the vocabulary's table says the title owes an entry: a title that owes none
on a branch that edits `CHANGELOG.md` is refused too, the release preparation
(`chore(dist): prepare vX.Y.Z`) and a correction (`docs(changelog): text`) apart;
a release title and the branch's preparation commit name the same version, and a
correction title needs a commit on the branch correcting the CHANGELOG, which
`check-changelog` holds to adding no entry; and a branch that changes the C++
layout record, `docs/CPP_LAYOUT.yaml`, needs the breaking mark on its title. It runs on every title edit
and every push, and needs no build. Once the pull request that adds it has
reported it green, add **`PR title`** to the `main` ruleset's required checks,
before that pull request merges. A squash merge is then the only way onto `main`
(the ruleset allows that one method and the repository offers no other), and it
lands the title the check held, plus `(#N)`: the repository's squash title is
the pull request's title.

## How to protect `main` (repo-admin — you must do this in GitHub)

`main` is protected by **repository rulesets** (Settings → Rules → Rulesets) —
the modern mechanism, not classic branch-protection. Enforcement is the
**load-bearing** part: a ruleset whose Enforcement status is **Disabled** does
nothing at all. Only a repo admin (you) can change it; it is a repo setting, not
code, so it cannot live in this repo.

> Two rulesets exist on `main`:
> - **`main force push / delete`** — Enforcement **Enabled** (blocks force-push
>   and branch deletion). Leave it on.
> - **`main`** — the gate ruleset, currently Enforcement **Disabled**. This is
>   the one to configure + enable below. `Disabled` is the correct state until
>   the workflow is green on a real PR.

### Via the GitHub web UI

1. Repo → **Settings** → **Rules** → **Rulesets** → open the **`main`** ruleset.
2. **Target:** branch; included = the default branch (`main`).
3. Under **Rules**, enable:
   - **Require a pull request before merging** (blocks direct `git push` to
     `main`; every change goes through a PR + the check).
   - **Require status checks to pass**, then **Add checks** and select
     **`tools/run_ci.py (all gates)`** (the `name:` of the job reporting both
     parts of the sweep). ⚠️ The check only
     appears in that list **after it has run at least once** — that's why the
     rollout merges `ci-speed` (a green workflow run) *before* this step. Also add
     **`mutation testing`** here once its cache-seeding proof passes (see the
     mutation rollout note above), **`load scaling`** once it has reported
     green (see the load scaling note above), and **`PR title`** likewise (see
     the PR title note above) — all four are required merge gates.
4. Leave the **Bypass list empty** — any actor in it could merge around the gate
   (the ruleset equivalent of an admin override), reopening the hole this closes.
5. Set **Enforcement status: Enabled** (this repo's UI offers only **Disabled**
   and **Enabled**). **Do this last**, only after the check is green on a real
   PR — `Enabled` + a never-run/red required check blocks *every* merge into
   `main`.
6. **Save**.

### Via the `gh` CLI (equivalent)

Configure the rules in the UI (the rules payload is verbose over the API), then
flip enforcement on the existing `main` ruleset:

~~~sh
gh api repos/Jaetan/aletheia/rulesets            # list → note the `main` ruleset id
gh api -X PUT repos/Jaetan/aletheia/rulesets/<id> \
  -H "Accept: application/vnd.github+json" -f enforcement=active
~~~

The rulesets-API value `active` is what the UI labels **Enabled** (`disabled` =
**Disabled**; a third API value `evaluate` — dry-run / log-only — exists but is
**not** offered in this repo's UI). Verify with
`gh api repos/Jaetan/aletheia/rulesets/<id>`.

After this, a `--no-verify` push can still skip the *local* hook, but GitHub
refuses to merge any PR whose `tools/run_ci.py (all gates)` check is not green —
the recurring "a gate that had to run wasn't run" failure becomes structurally
impossible on `main`.

## Known footguns (baked into the draft, but the likely iteration points)

- **C++/LLVM is the #1 risk.** `ubuntu-24.04` defaults to `gcc-13` / `clang-18`,
  but the build uses `clang-23` (the supported toolchain, see
  [BUILDING.md § Toolchain support policy](BUILDING.md#toolchain-support-policy)),
  and every C++ lane (ctest, clang-tidy, ubsan) pins it. `clang-23` is not in
  the runner's default apt, so the workflows install it from `apt.llvm.org`
  (cached). Expect this section to go red first.
- **Diff base.** Every gate scoped by the branch reads what it changed
  against a local `main` ref: the mutation, coverage and benchmark lanes, the
  sweep's staleness choice and the pin gates through
  `tools/_branch_diff.py` (`git diff main...HEAD`), and `run_ci`'s IWYU
  `--diff` through `changed_agda_files` (`git diff --merge-base main`, the
  working tree). The checkout needs `fetch-depth: 0` **and** a local `main`
  ref (the workflows fetch it explicitly): without them the import gate exits
  non-zero, unable to read the diff, and the others run whole. On a
  `push`-to-`main` run the branch's diff is empty, so only `iwyu --self-test`
  gates there, which is fine because the PR trigger is where it gates the diff.
  A pin gate holds a fact about an exactly pinned tool and logs whether the
  branch moved its pin: what the mutation lane adds is what Mull's plugin
  emits and withholds, that the three C++ slices union to the whole tree's
  census, how cargo-mutants deals its shards, and what mutmut has no operator
  for.
- **Cache key** = `{os, GHC 9.12.2, Agda 2.9.0, stdlib v2.4.1}`; accept a full
  rebuild on miss.

## IWYU scope on the merge path (resolved)

The merge gate runs IWYU `--all` (whole tree — airtight against cross-file
deadness), the local pre-push hook keeps `--diff` (branch-scoped — fast). The
knob is `tools/run_ci.py --iwyu-all` (env `ALETHEIA_IWYU_ALL=1`); the PR
workflow passes it, the hook does not. `--diff` only checks files that changed
vs `main`, so a dead import created by *deleting the last consumer in another
file* slips through it; `--all` catches that, at the cost of refreshing every
`.agdai` (acceptable on the cached server runner).

## Already done (2026-06-06)

While scoping this, a pre-existing bug was found and fixed (`feeac9f`):
`gha-checks.yml` invoked the meta-gate checkers as `python3 tools/check_*.py`,
which `ModuleNotFound`s after the `python -m tools.X` migration (the migration
missed the workflow). The action-pin + permissions meta-gates had therefore been
erroring silently in GHA. Fixed to `python3 -m tools.<check>`.

## The workflow (committed)

The full sweep lives in
[`.github/workflows/pr-full-ci.yml`](../../.github/workflows/pr-full-ci.yml)
(it was the v1 draft formerly inlined here). It runs `tools/run_ci.py` on
`pull_request` + `push: main` in parts, each on a runner of its own running the
build and some of the lanes (`--lanes`), and a job named
`tools/run_ci.py (all gates)` passes only when every part did. It declares a
read-only `permissions:` block.

GHC, Agda and the kernel library come from
[`.github/workflows/prepare.yml`](../../.github/workflows/prepare.yml), which
every workflow that builds the kernel calls before its own jobs. It installs
the toolchain via `ghcup` directly (no third-party action to SHA-pin), saves
GHC and the cabal store in the caches, builds the library over the newest
build tree saved, and hands both to the jobs of its run as artifacts. A job
takes the toolchain from the caches, or from the artifact where a cache has
none, and the library's tree from the artifact. So no job compiles Agda beside
its own work, and the kernel is compiled again only where that is the point: by
the release, which ships what it built from empty, and by the
reproducible-build gate. GitHub reads a required check whose job was skipped as
passed, and skips a job when one it needs fails, so a job that reports a
required check always runs, and fails unless each job it needs succeeded.

The workflow passes the
repo's own GHA meta-gates locally (`actionlint`, `check_action_pins`,
`check_workflow_permissions`) and `check-spdx-headers`. The toolchain steps —
especially the C++/LLVM lane — are the expected iteration points on the first
real PR run (see footguns above).
