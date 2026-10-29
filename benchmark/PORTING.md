# Re-proving and re-triaging ported benchmark files in the new design

Repo: /home/batixx/Desktop/WellDefined (Lean 4). Read CLAUDE.md first ("Running Lean
(hard rules)", "Conventions"), then `benchmark/README.md` (how the port works, differences,
markers), then `Archive/benchmark/README.md` (markers and buckets) and the old collection's
`RESULTS.md`. `Playground.lean` §3–§6 explains the new attribute; `WellDefinedBenchmark.lean` has the named tactics (`wd_arith`, `wd_lt_tactics`, `wd_free_bot`, `wd_erdos`,
`wd_split`, `wd_leaves`, `wd_conds`).

Each file `benchmark/<path>.lean` was generated from the hand-maintained old file
`Archive/benchmark/<path>.lean` (compare with it). The old file is fully triaged: every failing
check there has a bucket comment, every hand proof and sorry is there. Your job is to make the new
file equally complete in the new design.

## The new design in brief

- A definition `@[well_defined if [c₁, …] by tac] def f …` is checked when it is declared: each
  `cᵢ` must be well defined assuming the earlier ones, and the body must be well defined assuming
  all of them. On failure the error is `could not prove that 'f' is well defined assuming its
  conditions, unsolved obligations: …`, and `f` counts as a failing check. Its conditions are
  still registered, so uses of `f` must establish them.
- `h_wd` (or `h_wd_1`, `h_wd_2`, …) name the conditions inside the `by` block. Obligations arrive
  with binders introduced. `all_goals try wd_conds` is what the generator put on ported
  definitions: it closes obligations that follow from the conditions themselves.
- Statements: `attribute [well_defined by tac] X` checks the theorem `X` of this file.
  `#well_defined_obligations X` shows when `X` is well defined in terms of its parameters (the
  obligations of its statement not following directly from its hypotheses; no discharger is run,
  so it does not say what `grind` proves: the error of the attribute lists the unsolved goals).
  For a definition it shows the conditions of its tag; what the tag's check is missing is listed
  by its error.
- An untagged definition is always well defined. `linter.wellDefined.untagged` warns (at the end
  of the file) about untagged definitions that directly use tagged terms (with or without
  conditions): tag them (`@[well_defined if …]`, or `@[well_defined]` to check totality).
- `well_defined% (bar as)` in a condition elaborates to the explicit conditions of `bar` at `as`.
- No `for body`, `well_defined_iff`, `wd_unfold`, `X.WellDefinedAt`, `X.wellDefinedAt_iff` in new.

## What to do, per file

1. Make it compile (errors other than `could not prove`). Typical causes: a condition printed by
   the dump that does not elaborate (add type ascriptions, fix binder names; mark `-- port:`),
   leftover old syntax in tactic blocks (`wd_unfold`, `unfold X.WellDefinedAt`,
   `X.wellDefinedAt_iff`), a `by` block whose goals changed shape.
2. **Failing definitions.** Where old had `well_defined_iff … if [] := proof` (now commented out
   below the definition with `-- port:`), the definition got the simplified conditions (often
   none) and its body check needs that proof: move/adapt it into the definition's `by` block
   (`@[well_defined if [...] by …]`), e.g. `all_goals first | wd_conds | <old proof steps>`. If
   the old iff was sorried with a reason, use `sorry` with the same `-- sorry:` reason. Remove
   the commented-out iff once its content is used (or keep it if still informative).
   If a definition contains genuine junk that old reported at its uses (typically a constant
   like `gamma := limsup (… / n ^ 2)`, or a condition independent of the arguments), the
   definition now fails itself: triage it with a bucket comment directly above its
   `@[well_defined …]` attribute (or docstring), carrying over the old verdict of the affected
   statements, and note in your report which statements now pass because of this.
3. **Failing statements.** If old certified it (with or without a `by` proof), make it pass
   again: adapt the proof (obligations now mention explicit conditions instead of
   `f.WellDefinedAt`, so `wd_unfold` steps are gone; named tactics still apply). If old triaged
   it as failing, keep the triage comment (above `#well_defined_obligations X`) if the reason
   still applies; update it if the obligation changed.
4. **New failures** that old did not have: find out why (design difference, a bug fixed since
   the old run, e.g. the pattern-matching fix of 2026-10-26 that exposes formerly dropped
   obligations, or a checker bug in new) and prove or triage them. Report each.
5. Sorries only with a real reason (`-- sorry: …`); unclear truth → `-- UNRESOLVED: …` and leave
   it failing.

## Lessons from the first waves (miniF2F, LeanTriathlon, Green)

- A definition's `by` block also runs on the well-definedness obligations of its *conditions*,
  where `h_wd` does not exist yet: put `wd_conds` (or a tactic not mentioning `h_wd`) first, and
  use `all_goals try first | …` so that a genuine leftover stays a `could not prove` failure
  instead of a tactic error (which hides the definition from the failing checks).
- Conditions of `sInf`/`sSup` arrive as separate goals (`Nonempty`, `BddBelow`) rather than one
  conjunction; `OrderBot.bddBelow _` closes `BddBelow` on `ℕ`.
- `well_defined% (bar x)` in a condition is one conjunction `h_wd`; `wd_conds` now splits it.
- Parameter types of a definition (including instance binders) are checked left to right: an
  upstream `variable` order can make a definition fail (`order`).
- Junk in a constant, or in a condition independent of the arguments, fails the definition
  itself; triage it above the attribute with the old verdict of the affected statements, which
  may now pass (list them in the report).
- Dump artefacts: elided proofs `⋯` in a condition (write them out), dummy binders `∀ (x : ℕ),`
  and trivial conditions (harmless; drop them if they cause warnings).
- `wd_split` uses `apply And.intro`, which also splits `<` on some orders (`Cardinal`); `intros`
  introduces `≠`.
- (OEIS) An alternative of `first` that makes progress without closing its goal (`rcases … <;>
  simp`) stops `first`: end such alternatives with `done`.
- (OEIS) A condition false for (almost) every argument (a `let` before its guard, a `∀` over
  junk inputs independent of the arguments) makes the definition unusable: drop it and triage the
  junk at the definition. Huge dumped conditions that time out: replace them by the few that
  matter, or by `@[well_defined]` plus a triage comment.

## How to check

`python3 scripts/benchmark.py run <suite> <Name>` from the repo root (one file at a
time; log in `.lake/new-<suite>/<Name>.log`). `python3 scripts/benchmark.py triaged <suite>`
lists every failing check of the last runs and whether it has a triage comment. HARD
RULES: at most ONE Lean process at a time; no lean-lsp MCP tools; experiments in a scratch copy
under /tmp/claude-1000/<your-subdir>/ with `lake env lean -Dpp.unicode.fun=true
-DautoImplicit=false -DrelaxedAutoImplicit=false <file>` (miniF2F: only
`-Dpp.unicode.fun=true`). Never `lake build`, `lake test`, `-j`. No background shells or wait
loops left running when you finish.

Do not edit anything outside your files: not `WellDefinedBenchmark.lean`, not the mirrors,
not `Archive/`, not `benchmark.py`, not README/CLAUDE.md, not other agents' files, not
`status.tsv`/`RESULTS.md` unless your brief says you own the collection. Never extend
`wd_discharger` (miniF2F's existing local extensions stay as they are). Do not commit. Missing or
wrong tags, reusable tactics and checker bugs go into the report.

## Final report (your last message; keep it compact)

(a) per collection: checks, certified (discharger alone / named tactics / hand proof / sorry),
failing by bucket; (b) every verdict that differs from old (old → new, with the reason); (c) every
new sorry and UNRESOLVED; (d) every `-- port:` edit beyond the generated ones; (e) checker/tag
findings, especially bugs or behaviour differences of the new design.
