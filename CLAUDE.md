# WellDefined

Lean 4 / Mathlib metaprogramming library for **well-definedness conditions**: Mathlib totalizes
partial functions with junk values (`x / 0 = 0`, `riemannZeta 1`, `sSup ∅`). Patterns record where a
function is meaningful; a Dafny/Event-B style operator turns a statement into obligations; proofs of
those become kernel-checked certificates `foo.well_defined`. The test bed is 50 open number-theory
conjectures from `formal-conjectures`.

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. This is the only `CLAUDE.md`.

**The focus is `old/`.** The original design in `old/WellDefinedOld/` is the one being audited,
stress tested and developed. `new/` holds a later redesign that the user was asked to add but
disagrees with; it is kept deliberately and not worked on. Treat it as reference material, and do
not port, "fix", or align `old/` towards it unless asked.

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
| `new/WellDefined/` | `WellDefined` | no | the redesign (commit `9540d9a`), reference only: `Pattern`, `Resolve`, `Check`, `Attribute` |
| `new/WellDefinedTest/` | `WellDefinedTest` | some files | its tests, derived file-by-file from the old ones |
| `new/WellDefinedConjectures/` | `WellDefinedConjectures` | **all of Mathlib** | conjectures tagged with the *new* attribute; `MathlibTags.lean` + `NumberTheory/{Erdos,OEIS,Wikipedia,Green}.lean`, each with a tagged `…Copy.lean` |
| `old/Playground.lean` | – | yes | tutorial by example; **read this first** to learn the API |
| `new/Playground.lean` | – | yes | the same for the redesign |

Both trees use `namespace WellDefined` and define the same command/attribute names, so a file can
import `WellDefinedOld` or `WellDefined`, never both. `WellDefinedConjectures` imports the new one.

## Running Lean (hard rules)

- **15 GiB RAM.** Run one Mathlib-importing Lean process at a time; the editor's Lean worker counts.
- **Do not build `WellDefinedConjectures`** (or any file importing it) unless the user asks: it
  imports all of Mathlib. Check single files instead.
- Fast loop, seconds, no Mathlib: `lake build` (both core libs are default targets), then
  `lake env lean -Dpp.unicode.fun=true old/WellDefinedOldTest/Basic.lean`.
  The `-D` is required: `lake env lean` ignores the lakefile's `leanOptions`, and the expected
  messages use `↦`. `lake build WellDefinedOldTest.Basic` (module name) applies the options itself.
- Core-only test files: `Basic`, `Instances/Unfold`, `Statement/{Basic,Compositional,Features,Regressions,Specs}`.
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
   `WellDefinedOld` (e.g. a new `lean_lib` with `srcDir = "old"`) and its own copy of the Mathlib
   tags; it cannot reuse `new/WellDefinedConjectures/MathlibTags.lean`.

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
