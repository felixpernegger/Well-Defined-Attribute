# WellDefined

Lean 4 / Mathlib metaprogramming library for **well-definedness conditions**: Mathlib totalizes
partial functions with junk values (`x / 0 = 0`, `riemannZeta 1`, `sSup ∅`). Patterns record where a
function is meaningful; a Dafny/Event-B style operator turns a statement into obligations; proofs of
those become kernel-checked certificates `foo.well_defined`. The test bed is the benchmarks in
`benchmark/` (miniF2F, LeanTriathlon, every collection of `formal-conjectures`).

**The focus is everything outside `Archive/`. If not explicitly mentioned otherwise, assume an
instruction does not concern `Archive/`.** The design in `WellDefined/`
(`@[well_defined if … by …]`, checked where it is declared) is the one being audited, stress
tested and developed, and instructions and prompts concern it unless they say otherwise.
`Archive/` holds the design before it (`@[well_defined for body]`, `prove_well_defined`); it is
**frozen**: do not work on it, run it or keep it in sync, and only read it as reference (e.g. how
a benchmark verdict was reached there).

**Commit after every finished task.** When the work for a prompt is done and verified, commit it
(short imperative subject, body only if the why is not obvious). Do not leave finished work
uncommitted, and do not mix unrelated changes into one commit.

## Layout

The current design lives at the top level; the old one in `Archive/`, selected per Lake lib via
`srcDir = "Archive"` in `lakefile.toml`. Work happens outside `Archive/`.

| Path | Lake lib | Mathlib? | What |
|---|---|---|---|
| `WellDefined/` | `WellDefined` | no | **the design we work on**: `Pattern`, `Resolve`, `Check`, `Attribute`, `Linter`; `Mirror*` (Lean side of `mirror.py`) |
| `WellDefinedTest/` | `WellDefinedTest` (test driver) | some files | its `#guard_msgs` tests |
| `Playground.lean` | – | yes | tutorial by example; **read this first** to learn the API |
| `PlaygroundEdgeCases.lean`, `doc/well_defined.{tex,pdf}` | – | no | the semantics by edge case: what is checked, what is assumed, what a passing check does not say. Every claim is a `#guard_msgs` test; the PDF (4 pages, `lualatex`) has the same section numbers. Update both when the checker's behaviour changes |
| `WellDefinedMathlib/` | `WellDefinedMathlib` | **parts** | tags for Mathlib, core (`Init`, `Std`) and the vendored libraries, one module per mirrored module; `Core.lean` aggregates core. See below |
| `benchmark/` | – (+ `WellDefinedBenchmark`, `WellDefinedBenchmark.lean`) | yes | miniF2F, LeanTriathlon and formal-conjectures (`FormalConjectures/<Collection>/`, every collection), one file per problem, run file by file (`benchmark/README.md`; procedure for re-proving and triaging, also the brief for subagents: `benchmark/PORTING.md`); each collection's `RESULTS.md` |
| `WellDefinedConjectures/` | `WellDefinedConjectures` | **all of Mathlib** | an earlier experiment restating conjectures as `def … : Prop` (not the convention, see below); `MathlibTags.lean` + `NumberTheory/…` |
| `scripts/` | – | – | `benchmark.py` (runs the benchmarks of `benchmark/`, and has the old design's generators), `mirror.py` (maintains the mirror), its Lean drivers `MirrorDump.lean`, `MirrorDumpCore.lean`, `MirrorScan.lean`, `MirrorUntagged.lean`, `MirrorUntaggedCore.lean`, `StatementUsage.lean`, and `data/` (usage counts of formal-conjectures) |
| `Archive/` | `WellDefinedOld`, `WellDefinedOldTest`, `WellDefinedOldMathlib`, `WellDefinedOldBenchmark` | | **frozen** old design, its tests, its mirror, its benchmarks (`Archive/benchmark/`), `Archive/AUDIT.md`, `Archive/Playground.lean` |

Both trees use `namespace WellDefined` and define the same command/attribute names, so a file can
import `WellDefinedOld` or `WellDefined`, never both.

## The design

A definition `@[well_defined if [c₁, …] by tac] def f …` is checked when it is declared: each
`cᵢ` must be well defined assuming the earlier ones, and the body assuming all of them; the type
is checked too, where a condition is assumed from the last parameter it mentions on (and after the
conditions before it), so `(a b : ℕ) (x : Fin (a / b + 1))` is fine with `if b ≠ 0`; the
conditions are registered for the uses of `f` even if the check fails (an untagged definition counts
as total; the linter `linter.wellDefined.untagged` warns at the end of the file about untagged
definitions and instances that directly use terms whose tag has conditions (`1 / 1` counts; a term
tagged `if []` does not, so only definitions using terms with conditions need a tag, and where the
linter is silent "untagged, hence total" is justified; `mirror.py untagged` reports the same for
the definitions of Mathlib and core, which are not compiled with the linter); an instance
is exempt once a pattern mentions it, e.g. `x / y` at its type; the linter
`linter.wellDefined.usesUntagged` warns at a checked declaration or pattern that relies on such an
untagged definition of the project, directly or through other untagged ones: the current file and
the modules with the same root name, see `uncoveredUses`; `#well_defined_obligations` says so too).
`declare_well_defined (xs) : p if [cs] by tac` tags any term pattern `p` (other modules'
declarations, notation, generic instances, partial applications) and is checked like the attribute:
binder types, conditions, and the value of `p` (the definition at its head, or the instance
projections at its head unfolded down to the body of the instance); `declare_well_defined trusted …`
skips the check (linter `linter.wellDefined.trusted`, which also reports a checked pattern that has
no value to check: an operation of a class at a variable instance, a structure projection, an
axiom). A pattern that takes conditions away from terms that needed them (a specialization
`f 1` of a tagged `f x`, a concrete type for a pattern of a class, a tag of notation whose instance
is a tagged function, or a general tag declared after its exception) is reported by the linter
`linter.wellDefined.override`, checked or not; conditions it states again do not count. A condition that only delegates (`∀ᶠ x in l, DefinedAt (f x)`) must hold where everything is
defined: its check has the obligation `∀ᶠ x in l, True` (not for `∀`/`→`/`∧`, where it is trivial).
A check holds for the definition as stated: an operation of a class at a variable instance without
a pattern (`a / b` for `[Div α]`) is not covered at its instances (linter
`linter.wellDefined.genericInstance`, definitions only). `attribute [well_defined by tac] X` certifies the theorem `X` of the
current module; `#well_defined_obligations X [args]` shows when `X args ys` is well defined in
terms of the remaining parameters (for a definition the conditions of its tag, for a theorem the
obligations of its statement not following directly from its hypotheses, plus those of the
supplied arguments; no discharger); `well_defined% (bar x)` elaborates to the conditions of `bar` at `x`; `h_wd` names
the conditions inside `by`. Junk in a definition (a constant, a condition independent of the
arguments) is therefore reported once, at the definition.
Compared with `Archive/` there is no `for body`/`foo.WellDefinedAt`, `well_defined_iff`,
`prove_well_defined` of imported declarations, `#well_defined_status` or `wd_unfold`; new-only are
value checking against the tag's own conditions, `DefinedAt (f a b)` on function parameters (an
opaque proposition: provable only from the conditions), the `uncheckedValue`, `untagged`, `usesUntagged`,
`trusted`, `genericInstance` and `override` linters, `by` on the attribute (run without error recovery: a failing tactic
adds no certificate) and checked `declare_well_defined`.

## Tags for Mathlib: the mirror `WellDefinedMathlib`

Tags for Mathlib live in the sparse mirror `WellDefinedMathlib/`, maintained with
`scripts/mirror.py`. **Before tagging or touching the mirror, read
`WellDefinedMathlib/CLAUDE.md`** (homes, checklists, priorities, review rule, Questionable).

## Running Lean (hard rules)

- **15 GiB RAM.** Run one Mathlib-importing Lean process at a time; the editor's Lean worker counts.
- **Do not build `WellDefinedConjectures`** (or any file importing it) unless the user asks: it
  imports all of Mathlib. Check single files instead.
- Fast loop, seconds, no Mathlib: `lake build` (`WellDefined` is a default target), then
  `lake env lean -Dpp.unicode.fun=true WellDefinedTest/Basic.lean`.
  The `-D` is required: `lake env lean` ignores the lakefile's `leanOptions`, and the expected
  messages use `↦`. `lake build WellDefinedTest.Basic` (module name) applies the options itself.
- Core-only test files: `Basic`, `Instances/Unfold`,
  `Statement/{Basic,Compositional,Features,Linter,Regressions,Specs}`,
  `Module/{Defs,Use,UseAll}` (build with `lake build WellDefinedTest.Module.Use…`, they import each
  other), `Mirror/Core` (the core tags; needs `python3 scripts/mirror.py sync --core` or
  `lake build WellDefinedMathlib.Core` first).
  Mathlib ones (`Mathlib`, `Instances/Pattern`, `Statement/Mathlib`): one at a time, ~15 s each.
- `sync`, `bump`, `dump` and `scan` each run one Mathlib-sized Lean process at a time; do not
  build `WellDefinedMathlib` or `FormalConjecturesForMathlib` with plain `lake build` when they
  are not up to date (Lake builds in parallel), use `mirror.py build`. A change to `WellDefined`
  invalidates the whole mirror (a rebuild of ~40 min).
- **Do not rebuild the mirror to verify a change.** Verify edits to `WellDefined` or the mirror by
  checking the affected files with `lake env lean -Dpp.unicode.fun=true FILE` (an out-of-date
  build of the imports is fine). Rebuild (`mirror.py build`) only when the user asks, or before
  something that needs an up-to-date build: benchmark runs, `lake test`, `mirror.py dump`/`check`.
- `lake test` builds all of `WellDefinedTest`; at most once per task, in the background.
- Benchmarks: `python3 scripts/benchmark.py run SUITE [-j 3] [NAME…]`, `buckets SUITE`,
  `triaged SUITE [--list]` (`benchmark/README.md`); `-j 3` is the most that fits.

## Known bugs and audit state

`WellDefinedTest/Statement/Regressions.lean` has one section per fixed bug (including the four
fixes found with the benchmarks and ported from old); check it before reporting something as new.
`Archive/AUDIT.md` audits the old design (F1–F21, line numbers stale); findings in the shared parts
(`Pattern`, `Resolve`) may still apply here and were not re-checked: F18 (conflicting patterns from
sibling modules combine without a warning), F21 (duplicated binder handling, `stx[i]` indexing,
silent fuel limits); F20 (overlapping `match` arms) is fixed here: each alternative assumes that the
earlier patterns did not match (from the matcher's splitter). Seen in the benchmarks
(`benchmark/**/RESULTS.md`, "Findings"): a `let` value is checked at its uses, under their guards,
since 2026-11-09 (it was checked at the `let`, before a guard following it); obligations keep their whole context since 2026-10-29 (pruning it to the hypotheses
sharing a variable dropped those implying an obligation only through a `∀`). A function argument of an
operation is checked everywhere unless the operation's tag delegates it with `DefinedAt` (`∀ x ∈ s`
for `∑`, `''`, `InjOn`, `countP`; `∀ᶠ` for filters; `∀ᵐ` for integrals, since 2026-10-29); untagged
consumers still get obligations for every argument. An operation on functions applied to a point
(`(f / g) x`) is checked at the point (`f x / g x`).

The review of 2026-11-30 (regressions from "A function that is not a `fun` …" on) fixed: functions
that are not a `fun` were only eta-expanded as arguments (not as the body of a `fun`, a branch, a
point-free value, or under `DefinedAt`); `let`/`show` at the head of an application hid the head;
delegation was decided per expression, not per pattern variable (`op f f`); a notation tag was
checked only down to `Div.div x y`; recursive definitions through a non-reducible function alias,
`opaque` bodies and `partial def`s were not checked; `DefinedAt` could be unfolded; a recovered
tactic error still added the certificate. Left open on purpose (decisions for the user): specificity
is a count of keys, not subsumption (see below); `local`/`scoped` conditions on a definition make
it total outside the scope; nesting of delegating conditions counts towards
`well_defined.maxConditionDepth`; instance arguments are not checked. Since then the conditions are
assumed in a definition's (and a pattern's) own type; the mirror was only partly checked against
this (110 of the 277 modules whose tags have conditions, read-only, no failures), and
`constantCompletion` in `benchmark/FormalConjectures/OpenQuantumProblems/35.lean` (triaged
`junk, benign` because of the old rule) was not re-run.

## To reconsider soon: tags per class, and overrides (2026-10-31)

**This design decision is provisional and should be revisited in the near future.** The
`sSup`/`sInf`/`iSup`/`iInf` tags sit on `ConditionallyCompleteLinearOrderBot` (`sSup s if
[BddAbove s]`, `sInf s if [s.Nonempty]`, the hypotheses of Mathlib's lemmas there), with per-type
tags for `ℝ` and `ℤ` (`[s.Nonempty, BddAbove s]` / `[s.Nonempty, BddBelow s]`) and total ones for
`ℕ∞`, `ℝ≥0∞`, `EReal`. The general class would be `ConditionallyCompleteLattice` with the symmetric
pair, but an exception cannot be stated per class: a pattern's specificity ignores instance
arguments (`PatternEntry.specificity`), so a tag on a stronger class is combined with the general
one instead of replacing it; only a concrete type wins. Discussed options:
- the resolver prefers the pattern with stronger instance hypotheses (A beats B if A's pattern, with
  A's instances as local instances, matches B's and not conversely); then exceptions are stated per
  class (`…LinearOrderBot`, `CompleteLinearOrder`, `CompleteLattice`);
- in any case (it already matters for concrete-type overrides): a more specific tag can relax
  conditions with a passing check, since the check proves a tag consistent, not honest; e.g.
  `declare_well_defined (s : Set ℕ) : sSup s if []` in a statement file certifies junk `sSup`.
  Proposed: a tag that drops conditions of a pattern it shadows must be marked (`override` with a
  reason, linted like `trusted`), checked at declaration and at resolution, and tags of foreign
  declarations are only allowed in the mirror. Since 2026-11-30 the linter
  `linter.wellDefined.override` reports such a tag where it is declared (`lintOverride` in
  `Attribute.lean`); there is no `override` marker, and patterns of modules that do not import
  each other are not compared. The mirror's deliberate exceptions (the `sSup` family and
  `limsup`/`liminf` at `ℕ∞`, `ℝ≥0∞`, `EReal`, …) will warn at the next build; not measured, the
  mirror was not rebuilt;
- no priorities (as for instances): a tag's rank decides what is certified, and a bare number
  would override without naming what it drops.

## Modules

Every Lean file outside `Archive/`, `WellDefinedConjectures/` and the drivers in `scripts/` (which
need the full environment; a non-module may import modules) is a module, laid out as lean4's
`scripts/Modulize.lean` makes them and as upstream formal-conjectures does: `module`, `public import`,
`@[expose] public section` (`WellDefined/` itself: `public meta section` for the metaprograms,
`DefinedAt` public and exposed). New files start that way
(`lake env lean --run scripts/Modulize.lean FILE`). The conditions of a declaration live in its
scope: the tag of a private declaration is exported only to `import all`, and a global tag of a
public declaration may only mention public constants (else an error). A value that its module does
not expose (`@[expose]`) is visible only there and with `import all M`; a check that needs it fails
with an error naming `M` instead of being skipped. Mirror modules then get `import all M` by hand
(only where needed; `sync` keeps it); a benchmark proof that unfolds such a value gets `import all M` with a
`-- tool:` comment. Tests: `WellDefinedTest/Module/`.

## Conventions

- Tests: `/-- info|error: … -/ #guard_msgs in …`, `set_option linter.unusedVariables false` on
  top, division/subtraction patterns re-declared per file so tests do not depend on the mirror.
  A fixed bug gets a `#guard_msgs` regression under a `/-! ## … -/` header in `Regressions.lean`.
- Conjectures stay **theorems**, certified with `attribute [well_defined by …] X` after
  `#well_defined_obligations X`; do not restate them as `def … : Prop` (what
  `WellDefinedConjectures` does; a theorem has no useful "range of well-definedness", only a
  statement to check). The definitions a conjecture introduces get explicit conditions
  `@[well_defined if [...] by …]`; failing checks get a triage comment (buckets and markers in
  `Archive/benchmark/README.md` and `benchmark/README.md`). Tag Mathlib functions when in doubt;
  leave a comment when it is questionable.
- Hard-but-evidently-true obligations may be closed with `sorry` plus a one-line reason; say so in
  the report. The goal is finding junk uses and misformalizations, not heavy formalization.
- Mathlib style, 100 columns, a docstring on every declaration and a `/-! # … -/` module docstring.
