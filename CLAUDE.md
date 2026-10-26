# WellDefined

Lean 4 / Mathlib metaprogramming library for **well-definedness conditions**: Mathlib totalizes
partial functions with junk values (`x / 0 = 0`, `riemannZeta 1`, `sSup ∅`). Patterns record where a
function is meaningful; a Dafny/Event-B style operator turns a statement into obligations; proofs of
those become kernel-checked certificates `foo.well_defined`. The test bed is 50 open number-theory
conjectures from `formal-conjectures`.

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. This is the only `CLAUDE.md`.

**The focus is `old/`.** The original design in `old/WellDefinedOld/` is the one being audited,
stress tested and developed. `new/` holds a later redesign that the user was asked to add but
disagrees with; it is kept deliberately and not worked on, except for the benchmarks ported to it
on request (`new/benchmark/`). Treat it as reference material, and do not port, "fix", or align
`old/` towards it unless asked.

**Commit after every finished task.** When the work for a prompt is done and verified, commit it
(short imperative subject, body only if the why is not obvious). Do not leave finished work
uncommitted, and do not mix unrelated changes into one commit.

If not explciitly stated otherwise, instructions and prompts only concern the old version, not the new one.

## Layout

Two complete designs live side by side, selected per Lake lib via `srcDir` in `lakefile.toml`.
Work happens in `old/`; `new/` is listed for completeness.

| Path | Lake lib | Mathlib? | What |
|---|---|---|---|
| `old/WellDefinedOld/` | `WellDefinedOld` | no | **the design we work on**: `Pattern`, `Attribute`, `Resolve`, `Statement` |
| `old/WellDefinedOldTest/` | `WellDefinedOldTest` (test driver) | some files | its `#guard_msgs` tests |
| `old/AUDIT.md` | – | – | audit of the old design, see below |
| `old/WellDefinedMathlib/` | `WellDefinedMathlib` | **parts** | tags for Mathlib and core (`Init`, `Std`) declarations, one module per mirrored module; `Core.lean` aggregates core. See below |
| `old/Questionable/` | – | – | questionable tags, one `.md` per mirrored library (`Core`, `Mathlib`, …) |
| `old/scripts/` | – | – | `mirror.py` (maintains the mirror), `MirrorDump.lean`, `MirrorDumpCore.lean` (dump logic in `WellDefinedOld/MirrorDump.lean`) |
| `vendor/` | `FormalConjecturesForMathlib` | yes | vendored from formal-conjectures (`vendor/README.md`), ported to v4.35.0-rc2 |
| `vendor/LiveLeanTriathlonSorry/` | `LiveLeanTriathlonSorry` | yes | support layer of LeanTriathlon (`vendor/README.md`), ported to v4.35.0-rc2 |
| `old/benchmark/` | – (+ `WellDefinedBenchmark`, `old/WellDefinedBenchmark.lean`) | yes | miniF2F, LeanTriathlon, and formal-conjectures (`FormalConjectures/<Collection>/`, every collection) benchmarks for `prove_well_defined`, run file by file (`old/benchmark/README.md`, `old/scripts/benchmark.py`); junk-free refactoring of failing statements: `old/benchmark/REFACTORING.md` |
| `new/benchmark/` | – (+ `WellDefinedBenchmarkNew`, `new/WellDefinedBenchmarkNew.lean`) | yes | every benchmark of `old/benchmark/` ported to the new attribute (`new/benchmark/README.md`, procedure `new/benchmark/PORTING.md`); `benchmark.py … --new`; each `RESULTS.md` lists the verdicts that differ from old |
| `new/WellDefinedMathlibNew/` | `WellDefinedMathlibNew` | **parts** | copy of the mirror importing `WellDefined`, for `new/benchmark`; tags are maintained in `old/WellDefinedMathlib/` and copied; build with `mirror.py build --new` |
| `vendor/FormalConjecturesUtil/` | `FormalConjecturesUtil` | yes | `answer(…)` and attributes of formal-conjectures, for the formal-conjectures benchmarks |
| `new/WellDefined/` | `WellDefined` | no | the redesign (commit `9540d9a`), reference only: `Pattern`, `Resolve`, `Check`, `Attribute` |
| `new/WellDefinedTest/` | `WellDefinedTest` | some files | its tests, derived file-by-file from the old ones |
| `new/WellDefinedConjectures/` | `WellDefinedConjectures` | **all of Mathlib** | conjectures tagged with the *new* attribute; `MathlibTags.lean` + `NumberTheory/{Erdos,OEIS,Wikipedia,Green}.lean`, each with a tagged `…Copy.lean` |
| `old/Playground.lean` | – | yes | tutorial by example; **read this first** to learn the API |
| `new/Playground.lean` | – | yes | the same for the redesign |

Both trees use `namespace WellDefined` and define the same command/attribute names, so a file can
import `WellDefinedOld` or `WellDefined`, never both. `WellDefinedConjectures` imports the new one.

## Tags for Mathlib: the mirror `WellDefinedMathlib`

Tags for Mathlib declarations live in a sparse mirror of Mathlib: `WellDefinedMathlib.Mathlib.M`
(`old/WellDefinedMathlib/Mathlib/M.lean`) holds the tags that can first be stated in `Mathlib.M`
(their *home*: a minimal module importing every constant of the pattern, conditions and binder
types; often an instance's module, e.g. `a / b` for `DivisionRing` lives in
`Mathlib.Algebra.Field.Defs`). Core (`Init`, `Std`) is mirrored the same way
(`WellDefinedMathlib.Init.Data.List.Basic`, no Mathlib, builds in seconds); a core mirror imports
`WellDefinedOld` instead of `Core`. `WellDefinedMathlib/Core.lean` has a generated import block (all
core mirrors) and holds by hand only tags whose home is outside the mirrored libraries (`Lean`,
Batteries). The vendored `FormalConjecturesForMathlib` is mirrored the same way
(`WellDefinedMathlib.FormalConjecturesForMathlib.M`): the 112 modules declaring definitions that
formal-conjectures' statements use. The vendored copy predates 26 further such modules of the
current formal-conjectures (hypergraphs, `OrdinaryLines`, …); they need a vendor update first.
The vendored `LiveLeanTriathlonSorry` (LeanTriathlon) is mirrored the same way, in the modules
declaring its 21 definitions.
Each Mathlib mirror module imports its mirrored module, `Core` (hence all core tags) and the
mirrors of its nearest mirrored ancestors, so `declare_well_defined … for body` there sees every
pattern its body can use. Files outside the mirror only tag their own declarations.

- `#well_defined_home (xs) : p if [cs]` (in a scratch file importing Mathlib) prints the home.
- `python3 old/scripts/mirror.py add Mathlib.M` creates a mirror module; `sync` rewires imports,
  builds one module at a time, dumps, and refreshes the checklists; `sync --core` does this for
  the core mirror only (seconds, no Mathlib; `add` of core modules uses it); `check [-v]` reports
  misplaced tags, stale imports, uncatalogued `-- Questionable` comments and review coverage;
  `triage [PREFIX]` lists unreviewed declarations, likeliest junk first (signals `bang`, `panic`,
  `default`, `doc`, negative `guarded`, plus `junk lemma` and `statements` from the scan and the
  usage counts); `bump` after a Mathlib or toolchain update.
- Which Mathlib modules to tag: `old/Priority.md` (generated by `mirror.py plan`) ranks the
  modules of Mathlib by their *candidates*, definitions returning data that formal-conjectures'
  statements use (`old/scripts/data/statement_usage.tsv`, from `mirror.py usage ROOT` in a
  formal-conjectures checkout) or that have a junk lemma (`¬p → f x = 0`) or a triage signal and
  many uses in Mathlib (`.lake/wd_scan.json`, from `mirror.py scan`, ~6 min). Tag in rank order:
  `mirror.py add $(mirror.py plan --next 15)`, review every checklist entry of the batch, `sync`,
  `check` (prints the priority coverage), `plan`, commit. Junk of notation on concrete carriers
  (`a - b` in `ℝ≥0∞`) is listed separately at the end of `Priority.md`.
- In a mirror module the import block and the `--|` lines (checklist: signature + docstring of
  each declaration of `Mathlib.M`) are generated; the rest is hand-written. A tag goes below the
  checklist entry of its head; an entry is reviewed if a tag mentions it (`if []`: total), or if
  it has a hand-written line `-- total` or `-- skip: <reason>` (out of scope). Tags whose head
  is declared elsewhere, or whose home is another module, go below `## Tags of operations not
  declared in this module`.
- Scope of the core mirror: math and collections (`Init.Prelude`, `Init.Core`, `Init.GetElem`,
  `Init.Util`, Nat, Int, Fin, Rat, Option, Char, List, Array, Vector, String, …). Not mirrored:
  tactic internals (`Int.Linear`, `Int.Cooper`, `Nat.Internal.*`), machine numbers (UInt*/Int*/
  BitVec/Float, `-- skip:` where they appear in a mirrored module), IO, Std containers. Core
  mirrors cannot use Mathlib syntax (`Type _`, not `Type*`).
- Prefer tagging the function over the notation (`Nat.sub a b`, not `a - b`): `a - b` resolves by
  unfolding the instance, and the tag then covers the checklist entry. `xs[i]!` has one generic
  `GetElem?` tag.
- Questionable tags get a comment starting `-- Questionable:` and an entry in
  `old/Questionable/<Core|Mathlib|FormalConjecturesForMathlib>.md` (format in its `README.md`);
  stated conventions of core (`a % 0 = a`, `Nat.pred 0 = 0`, `[].tail = []`) are tagged as such.
- Review rule (from `MathlibTags.lean`): be restrictive about what counts as well defined; if the
  docstring does not say explicitly how edge cases are defined, tag it; do not tag hypotheses that
  are almost always present (e.g. T2 for manifolds); when in doubt tag, and comment questionable
  tags.
- `sync`, `bump` and `dump` each run one Mathlib-sized Lean process at a time; do not build
  `WellDefinedMathlib` or `FormalConjecturesForMathlib` with plain `lake build` when they are not
  up to date (Lake builds in parallel), use `mirror.py build`.
- Edits to `vendor/` are marked `-- WellDefined: …`; to update the vendored copy, replace it from
  formal-conjectures, re-apply the marked edits, then `mirror.py bump`.

## Running Lean (hard rules)

- **15 GiB RAM.** Run one Mathlib-importing Lean process at a time; the editor's Lean worker counts.
- **Do not build `WellDefinedConjectures`** (or any file importing it) unless the user asks: it
  imports all of Mathlib. Check single files instead.
- Fast loop, seconds, no Mathlib: `lake build` (both core libs are default targets), then
  `lake env lean -Dpp.unicode.fun=true old/WellDefinedOldTest/Basic.lean`.
  The `-D` is required: `lake env lean` ignores the lakefile's `leanOptions`, and the expected
  messages use `↦`. `lake build WellDefinedOldTest.Basic` (module name) applies the options itself.
- Core-only test files: `Basic`, `Instances/Unfold`, `Statement/{Basic,Compositional,Features,Regressions,Specs}`,
  `Mirror/Core` (the core tags; needs `python3 old/scripts/mirror.py sync --core` or
  `lake build WellDefinedMathlib.Core` first).
  Mathlib ones (`Mathlib`, `Instances/Pattern`, `Statement/Mathlib`): one at a time, ~15 s each.
- `lake test` builds all of `WellDefinedOldTest` (`lake build WellDefinedTest` for `new/`); at
  most once per task, in the background.

## The redesign in `new/`, for reference only

Only read this when a task mentions `new/`. The redesign merged "declare conditions" and "prove the statement" into a single checking
`@[well_defined if … by …]` and removed, from `old/WellDefinedOld/Statement.lean` and `Resolve.lean`:
`@[well_defined for body]` / `declare_well_defined … for body` (generated predicates
`foo.WellDefinedAt`), `well_defined_iff` (proven simplifications, `foo.wellDefinedAt_iff`),
`prove_well_defined` + `@[prove_well_defined]` (certify an existing decl, also imported ones),
`#well_defined_status`, `wd_unfold`, options `forBodyAutoDischarge` / `unfoldDepth`, and three env
extensions (`wellDefinedPredExt`, `wellDefinedIffExt`, `wellDefinedCertExt`). New-only: value
checking against the tag's own conditions, `DefinedAt` on function parameters, the
`uncheckedValue` linter, `by` on the attribute. `Pattern.lean` is the same in both up to one field.

## Known bugs and audit state

`old/AUDIT.md` audits `old/` (F1–F21). Its line numbers are stale. Most
findings were fixed before the snapshot; `old/WellDefinedOldTest/Statement/Regressions.lean` has
one section per fix, so check it before reporting something as new. Still open in `old/`:
F5 (`foo.WellDefinedAt` is a snapshot of the patterns visible when generated; nothing flags
staleness), F18 (conflicting patterns from sibling modules combine without a warning), F20
(overlapping `match` arms give false obligations), most of F21 (duplicated binder handling,
`stx[i]` indexing, silent fuel limits), and the §4 design questions about `MathlibTags`.

## Current workstream

1. Bug scan of `old/`. The user knows at least one bug. Reproduce with a scratch file under
   `lake env lean`, then add a `#guard_msgs` regression under a `/-! ## … -/` header in
   `Regressions.lean`.
2. Stress test `old/` en masse on formal-conjectures. Keep the conjectures as **theorems** and
   certify them with `prove_well_defined`; do not restate them as `def … : Prop` (that is what
   `new/WellDefinedConjectures` does, and the user does not want it: a theorem has no useful
   "range of well-definedness", only a statement to check). Tag the *definitions* a conjecture
   introduces with `@[well_defined for body]` and simplify with `well_defined_iff` where that helps
   (`old/Playground.lean` §4–6). Because of the namespace clash this needs its own tree importing
   `WellDefinedOld` (e.g. a new `lean_lib` with `srcDir = "old"`); Mathlib tags come from
   `WellDefinedMathlib` (seeded from `new/WellDefinedConjectures/MathlibTags.lean` and the
   `…Copy.lean` files), not from `MathlibTags.lean`.

## Conventions

- Tests: `/-- info|error: … -/ #guard_msgs in …`, `set_option linter.unusedVariables false` on
  top, division/subtraction patterns re-declared per file so tests do not depend on `MathlibTags`.
- Conjectures: one per section, `#well_defined_obligations` after it; definitions that had to be
  changed are marked `## This was changed`. Tag Mathlib functions when in doubt; leave a comment
  when it is questionable. (`new/WellDefinedConjectures` restates theorems as `def … : Prop`; do
  not copy that convention, see the workstream above.)
- Hard-but-evidently-true obligations may be closed with `sorry` plus a one-line reason; say so in
  the report. The goal is finding junk uses and misformalizations, not heavy formalization.
- Mathlib style, 100 columns, a docstring on every declaration and a `/-! # … -/` module docstring.
