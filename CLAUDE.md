# WellDefined

Lean 4 / Mathlib metaprogramming library for **well-definedness conditions**: Mathlib totalizes
partial functions with junk values (`x / 0 = 0`, `riemannZeta 1`, `sSup ∅`). Patterns record where a
function is meaningful; a Dafny/Event-B style operator turns a statement into obligations; proofs of
those become kernel-checked certificates `foo.well_defined`. The test bed is the benchmarks in
`new/benchmark/` (miniF2F, LeanTriathlon, every collection of `formal-conjectures`).

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. This is the only `CLAUDE.md`.

**The focus is `new/`.** The design in `new/WellDefined/` (`@[well_defined if … by …]`, checked
where it is declared) is the one being audited, stress tested and developed, and instructions and
prompts concern it unless they say otherwise. `old/` holds the design before it
(`@[well_defined for body]`, `prove_well_defined`); it is **frozen**: do not work on it, run it or
keep it in sync, and only read it as reference (e.g. how a benchmark verdict was reached there).

**Commit after every finished task.** When the work for a prompt is done and verified, commit it
(short imperative subject, body only if the why is not obvious). Do not leave finished work
uncommitted, and do not mix unrelated changes into one commit.

## Layout

Both designs live side by side, selected per Lake lib via `srcDir` in `lakefile.toml`. Work
happens in `new/` (and `vendor/`); the scripts are still under `old/scripts/`.

| Path | Lake lib | Mathlib? | What |
|---|---|---|---|
| `new/WellDefined/` | `WellDefined` | no | **the design we work on**: `Pattern`, `Resolve`, `Check`, `Attribute` |
| `new/WellDefinedTest/` | `WellDefinedTest` (test driver) | some files | its `#guard_msgs` tests |
| `new/Playground.lean` | – | yes | tutorial by example; **read this first** to learn the API |
| `new/WellDefinedMathlibNew/` | `WellDefinedMathlibNew` | **parts** | tags for Mathlib, core (`Init`, `Std`) and the vendored libraries, one module per mirrored module; `Core.lean` aggregates core. See below |
| `new/benchmark/` | – (+ `WellDefinedBenchmarkNew`, `new/WellDefinedBenchmarkNew.lean`) | yes | miniF2F, LeanTriathlon and formal-conjectures (`FormalConjectures/<Collection>/`, every collection), one file per problem, run file by file (`new/benchmark/README.md`; procedure for re-proving and triaging, also the brief for subagents: `new/benchmark/PORTING.md`); each collection's `RESULTS.md` |
| `new/WellDefinedConjectures/` | `WellDefinedConjectures` | **all of Mathlib** | an earlier experiment restating conjectures as `def … : Prop` (not the convention, see below); `MathlibTags.lean` + `NumberTheory/…` |
| `vendor/` | `FormalConjecturesForMathlib` | yes | vendored from formal-conjectures (`vendor/README.md`), ported to v4.35.0-rc2 |
| `vendor/LiveLeanTriathlonSorry/` | `LiveLeanTriathlonSorry` | yes | support layer of LeanTriathlon (`vendor/README.md`) |
| `vendor/FormalConjecturesUtil/` | `FormalConjecturesUtil` | yes | `answer(…)` and attributes of formal-conjectures, for the benchmarks |
| `old/scripts/` | – | – | `benchmark.py` (runs `new/benchmark/`), `mirror.py` (the mirror; see below for what works in new) |
| `old/Questionable/` | – | – | questionable tags, one `.md` per mirrored library (`Core`, `Mathlib`, …) |
| `old/` (rest) | `WellDefinedOld`, `WellDefinedOldTest`, `WellDefinedMathlib`, `WellDefinedBenchmark` | | **frozen** old design, its tests, its mirror, its benchmarks (`old/benchmark/`), `old/AUDIT.md`, `old/Playground.lean` |

Both trees use `namespace WellDefined` and define the same command/attribute names, so a file can
import `WellDefinedOld` or `WellDefined`, never both.

## The design

A definition `@[well_defined if [c₁, …] by tac] def f …` is checked when it is declared: each
`cᵢ` must be well defined assuming the earlier ones, and the body assuming all of them; the
conditions are registered for the uses of `f` even if the check fails (an untagged definition counts
as total). `declare_well_defined (xs) : f xs if [cs]` tags an existing declaration;
`attribute [well_defined by tac] X` certifies the theorem `X` of the current module;
`#well_defined_obligations X` lists obligations (✓/✗); `well_defined% (bar x)` elaborates to the
conditions of `bar` at `x`; `h_wd` names the conditions inside `by`. Junk in a definition (a
constant, a condition independent of the arguments) is therefore reported once, at the definition.
Compared with `old/` there is no `for body`/`foo.WellDefinedAt`, `well_defined_iff`,
`prove_well_defined` of imported declarations, `#well_defined_status` or `wd_unfold`; new-only are
value checking against the tag's own conditions, `DefinedAt` on function parameters, the
`uncheckedValue` linter and `by` on the attribute.

## Tags for Mathlib: the mirror `WellDefinedMathlibNew`

Tags for Mathlib declarations live in a sparse mirror of Mathlib:
`WellDefinedMathlibNew.Mathlib.M` (`new/WellDefinedMathlibNew/Mathlib/M.lean`) holds the tags that
can first be stated in `Mathlib.M` (their *home*: a minimal module importing every constant of the
pattern, conditions and binder types; often an instance's module, e.g. `a / b` for `DivisionRing`
lives in `Mathlib.Algebra.Field.Defs`). Core (`Init`, `Std`) is mirrored the same way (no Mathlib,
builds in seconds); a core mirror imports `WellDefined` instead of `Core`. `Core.lean` has a
generated import block (all core mirrors) and holds by hand only tags whose home is outside the
mirrored libraries (`Lean`, Batteries). The vendored `FormalConjecturesForMathlib` (112 modules
declaring definitions that formal-conjectures' statements use; 26 more need a vendor update) and
`LiveLeanTriathlonSorry` are mirrored the same way. Each Mathlib mirror module imports its mirrored
module, `Core` and the mirrors of its nearest mirrored ancestors. Files outside the mirror only tag
their own declarations.

The mirror was copied from the frozen `old/WellDefinedMathlib/` (2026-10-26) and is maintained here
now. **Tooling gap:** `python3 old/scripts/mirror.py build --new` (one module at a time) is the only
`mirror.py` command that supports it; `add`, `sync`, `check`, `triage`, `dump`, `plan` and
`#well_defined_home` depend on `old/WellDefinedOld/Mirror*.lean` and have not been ported. Until
they are, add tags by hand following the rules below, and build with `mirror.py build --new`.

- In a mirror module the import block and the `--|` lines (checklist: signature + docstring of
  each declaration of `Mathlib.M`) are generated; the rest is hand-written. A tag goes below the
  checklist entry of its head; an entry is reviewed if a tag mentions it (`if []`: total), or if
  it has a hand-written line `-- total` or `-- skip: <reason>` (out of scope). Tags whose head
  is declared elsewhere, or whose home is another module, go below `## Tags of operations not
  declared in this module`.
- Which modules to tag: `old/Priority.md` ranks the modules of Mathlib by the definitions that
  formal-conjectures' statements use or that have a junk lemma (`¬p → f x = 0`).
- Scope of the core mirror: math and collections (`Init.Prelude`, `Init.Core`, `Init.GetElem`,
  `Init.Util`, Nat, Int, Fin, Rat, Option, Char, List, Array, Vector, String, …). Not mirrored:
  tactic internals, machine numbers (UInt*/Int*/BitVec/Float, `-- skip:`), IO, Std containers.
  Core mirrors cannot use Mathlib syntax (`Type _`, not `Type*`).
- Prefer tagging the function over the notation (`Nat.sub a b`, not `a - b`): `a - b` resolves by
  unfolding the instance. `xs[i]!` has one generic `GetElem?` tag.
- Questionable tags get a comment starting `-- Questionable:` and an entry in
  `old/Questionable/<Core|Mathlib|FormalConjecturesForMathlib>.md` (format in its `README.md`);
  stated conventions of core (`a % 0 = a`, `Nat.pred 0 = 0`, `[].tail = []`) are tagged as such.
- Review rule: be restrictive about what counts as well defined; if the docstring does not say
  explicitly how edge cases are defined, tag it; do not tag hypotheses that are almost always
  present (e.g. T2 for manifolds); when in doubt tag, and comment questionable tags.
- Do not build `WellDefinedMathlibNew` or `FormalConjecturesForMathlib` with plain `lake build`
  when they are not up to date (Lake builds in parallel); use `mirror.py build --new`.
- Edits to `vendor/` are marked `-- WellDefined: …`; to update the vendored copy, replace it from
  formal-conjectures, re-apply the marked edits, then rebuild the mirror.

## Running Lean (hard rules)

- **15 GiB RAM.** Run one Mathlib-importing Lean process at a time; the editor's Lean worker counts.
- **Do not build `WellDefinedConjectures`** (or any file importing it) unless the user asks: it
  imports all of Mathlib. Check single files instead.
- Fast loop, seconds, no Mathlib: `lake build` (`WellDefined` is a default target), then
  `lake env lean -Dpp.unicode.fun=true new/WellDefinedTest/Basic.lean`.
  The `-D` is required: `lake env lean` ignores the lakefile's `leanOptions`, and the expected
  messages use `↦`. `lake build WellDefinedTest.Basic` (module name) applies the options itself.
- Core-only test files: `Basic`, `Instances/Unfold`,
  `Statement/{Basic,Compositional,Features,Regressions,Specs}`. Mathlib ones (`Mathlib`,
  `Instances/Pattern`, `Statement/Mathlib`): one at a time, ~15 s each.
- `lake test` builds all of `WellDefinedTest`; at most once per task, in the background.
- Benchmarks: `python3 old/scripts/benchmark.py run SUITE [-j 3] [NAME…]`, `buckets SUITE`,
  `triaged SUITE [--list]` (`new/benchmark/README.md`); `-j 3` is the most that fits.

## Known bugs and audit state

`new/WellDefinedTest/Statement/Regressions.lean` has one section per fixed bug (including the four
fixes found with the benchmarks and ported from old); check it before reporting something as new.
`old/AUDIT.md` audits the old design (F1–F21, line numbers stale); findings in the shared parts
(`Pattern`, `Resolve`) may still apply here and were not re-checked: F18 (conflicting patterns from
sibling modules combine without a warning), F20 (overlapping `match` arms give false obligations),
F21 (duplicated binder handling, `stx[i]` indexing, silent fuel limits). Seen in the benchmarks
(`new/benchmark/**/RESULTS.md`, "Findings"): guards of `Set.image`, `countP`, `Set.InjOn` domains
and `∀ᶠ n in atTop` are not used, so obligations arrive for every argument; a `let` before its
guard gets the obligations of its value unguarded.

## Conventions

- Tests: `/-- info|error: … -/ #guard_msgs in …`, `set_option linter.unusedVariables false` on
  top, division/subtraction patterns re-declared per file so tests do not depend on the mirror.
  A fixed bug gets a `#guard_msgs` regression under a `/-! ## … -/` header in `Regressions.lean`.
- Conjectures stay **theorems**, certified with `attribute [well_defined by …] X` after
  `#well_defined_obligations X`; do not restate them as `def … : Prop` (what
  `new/WellDefinedConjectures` does; a theorem has no useful "range of well-definedness", only a
  statement to check). The definitions a conjecture introduces get explicit conditions
  `@[well_defined if [...] by …]`; failing checks get a triage comment (buckets and markers in
  `old/benchmark/README.md` and `new/benchmark/README.md`). Tag Mathlib functions when in doubt;
  leave a comment when it is questionable.
- Hard-but-evidently-true obligations may be closed with `sorry` plus a one-line reason; say so in
  the report. The goal is finding junk uses and misformalizations, not heavy formalization.
- Mathlib style, 100 columns, a docstring on every declaration and a `/-! # … -/` module docstring.
