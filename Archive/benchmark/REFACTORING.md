# Refactoring failing statements into junk-free ones

An alternative to triage. Instead of only explaining in a comment why a failed
`prove_well_defined X` is harmless, rewrite `X` so that nothing in it can take a junk value.
Certify the rewrite with `prove_well_defined`, and prove in Lean that it is equivalent to the
original. The triage verdict ("benign", "self-guarding", …) then becomes a checked proof.

It was tried on the 13 failing LeanTriathlon statements (`LeanTriathlon/RESULTS.md`, section
"Refactoring the failing statements"): 9 refactored, certified and proved equivalent without
`sorry`; 4 postponed.

## Conventions

For a failing statement `X` in a benchmark file:

```lean
-- refactored: see `X.refactored` (certified) and `X.iff_refactored`.
-- <the original triage comment stays>
#well_defined_obligations X
prove_well_defined X                       -- original, unchanged, still failing

/-- `X` without junk values: <what changed>. Equivalent to `X` (`X.iff_refactored`). -/
theorem X.refactored … := by sorry         -- no `@[AMS]`/`@[category]`: not a new problem

#well_defined_obligations X.refactored
prove_well_defined X.refactored [by …]     -- must succeed

theorem X.iff_refactored : type_of% @X ↔ type_of% @X.refactored := by …
```

- **Keep the original:** never change the original statement, its triage comment or its check.
- **Not refactored:** for a statement that is not refactored, add
  `-- not refactored: <why>; postponed.` above its triage comment.
- **`type_of%`:** it is core Lean. Write `@X` when `X` has implicit or instance binders, so that
  the whole `∀ {…} […]` type is compared.
- **Sorries:** an evidently true but long equivalence step may be `-- sorry: <reason>`, as for
  obligations; an unclear one is `-- UNRESOLVED:`. Both are recorded in `RESULTS.md`.

## Rewrite patterns

| Junk pattern | Rewrite | Equivalence | Example |
|---|---|---|---|
| the guard comes after the partial operation (`f s = 0 ∧ s.re = 1/2`) | swap the conjuncts / hypotheses | `and_comm` | `critical_line` |
| a hypothesis implicitly excludes the degenerate case (`z ∈ (derivative p).roots`) | state the exclusion as a hypothesis before it (`derivative p ≠ 0`) | the junk value makes the original hypothesis false (`roots 0 = ∅`) | GaussLucas |
| self-guarding idiom (`0 < addOrderOf P`) | the intended predicate (`IsOfFinAddOrder P`) | the Mathlib iff (`addOrderOf_pos_iff`) | `NagellLutz1/2` |
| a partial operation in a set-builder or sum at one degenerate index (`p / q` at `q = 0`, the `n = 0` summand) | guard first in the set (`0 < q ∧ …`), shift the index (`n + 1`) | set equality (the junk element is not in the set anyway), `summable_nat_add_iff` | `koukoulopoulos_maynard` |
| junk at an empty object (`|A + A| / |A|` at `A = ∅`) | hypothesis `A.Nonempty` | the empty case holds separately (choose a witness by hand) | `Freiman` |
| junk at a degenerate size (`⨆ i : Fin n` at `n = 0`) | `[NeZero n]` | at `n = 0` the original hypotheses are contradictory | `bauer_fike` |
| truncated `ℕ` subtraction (`n - 1`, `k - 1`) | substitute `n + 1`, `k + 1` | the cases `n = 0`, `k = 0` checked by hand (`simp`, `choose` lemmas) | `starofdavid` |
| a function evaluated everywhere but used only near a point (`fun y ↦ ∑' …` in `~[𝓝[>] 0]`, `1 / y`) | restrict the domain (`Set.Ioi 0`), pull the filter back (`comap Subtype.val`), and add what is needed there (summability) as a hypothesis | `map_comap_of_mem` + `isLittleO_map`; derive the new hypothesis from the old one | `tauberian` |

## When it does not work (yet)

The pattern of the 4 postponed statements: the junk sits inside a definition or function that is
evaluated at every argument, while the statement only uses it in a limit or almost everywhere.
Examples are a density at `n = 0`, a normalisation at small `n`, a ratio of random variables on a
null set, and Farey fractions at `d = 0`. Two options exist:

- **Natural rewrite** (count from `n = 3`, divide by `n + 1`, positivity everywhere): the
  equivalence needs a limit or null-set argument (tens of lines).
- **Explicit default** (`if … then 0 else …`): the equivalence is trivial, but the default only
  makes the junk visible.

Both were postponed by decision (2026-10-25); keep such statements as they are, marked
`-- not refactored:`. The asymptotic failures of the formal-conjectures collections are mostly of
this kind.

## Procedure

1. Pick a failing statement and read its unsolved obligations (`.lake/<suite>/<Name>.log`) and its
   triage comment.
2. Choose a pattern above. Write `X.refactored` and run the file:
   `lake env lean -Dpp.unicode.fun=true <file>`, or `python3 Archive/scripts/benchmark.py run SUITE Name`.
3. Close what `wd_discharger` (plain `wd_unfold` + `grind`; never extend it) leaves:
   - `prove_well_defined X.refactored by …`. The goals arrive already introduced, with the
     theorem's binder names: do not `intro` them again.
   - The named tactics of `Archive/WellDefinedOldBenchmark.lean` help (`wd_split` unfolds and splits;
     `wd_leaves`, `wd_arith`, …).
   - To see the goals, put `trace_state` in a scratch copy.
4. Prove `X.iff_refactored`. **Never use `X` or `X.refactored` themselves in that proof**: they
   are sorried, so the equivalence would hold trivially.
5. Check the axioms in a scratch copy: append `#print axioms X.iff_refactored`. Only `propext`,
   `Classical.choice` and `Quot.sound` may appear. `sorryAx` is allowed only for a recorded
   `-- sorry:`, or when the statement itself mentions a sorried proof (as `NagellLutz2` mentions
   `NagellLutz1`); record that too.
6. Run the files of the collection (`benchmark.py run SUITE -j 3 …`). The log must have no
   `could not prove that 'X.refactored'`, and the original check fails as before.
7. Record the result in the collection's `RESULTS.md`: a table row with the statement, the junk,
   the rewrite and how the equivalence was proved; the postponed ones with their reasons; the
   counts.
