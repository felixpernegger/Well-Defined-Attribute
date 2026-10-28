# arXiv papers in the new design: results

The 30 files of `old/benchmark/FormalConjectures/Arxiv/` (one subfolder per arXiv id), ported to
the new design (`new/benchmark/README.md`): 89 statement checks (84 main statements and the 5
recursive local definitions `S`, `firstKindTerm`, `secondKindTerm`, `t`, `Formula.subst`, as in
old), and 73 local definitions checked against their explicit conditions where they are declared.
`status.tsv` is the last run.

**72 of the 89 statements are certified (2 through a `sorry`), 17 fail; no definition fails its
own check; every failure is triaged.** Old: 71 certified, 18 failing. No statement is false,
vacuous or weaker than intended because of junk; `TanArctanSum.x_succ` still depends on
`A n ≠ 0` (`A_ne_zero`, sorried: Cilleruelo 2008), as in old.

## Differences from the old design

None: every verdict is the old one, with the old triage comment (18 failures: 11
`junk, self-refuting`, 7 `junk, benign`).

## Summary

| Outcome | Statements |
|---|---|
| certified by `wd_discharger` alone | 53 |
| certified with a hand proof or `wd_eventually` in `attribute [well_defined by …]` | 17 |
| certified with a `sorry` (`x_succ`, `x_eq_tan_sum_arctan`, via `A_ne_zero`) | 2 |
| **certified** | **72** |
| `junk, self-refuting` | 11 |
| `junk, benign` | 6 |
| **failing** | **17** |

The old hand-proved `well_defined_iff` of local definitions are now the `by` blocks of their
`@[well_defined …]`: `k`, `directionLift`, `maximalLength`, `S'`,
`MultiplicativelyIndependent`, `finiteAdditiveConvolution`, `Φ`, `FourProp`, `minModulus`, `x`,
`kernel`, `angleSum` (16 statements old counted as "through a `well_defined_iff`" are now
certified by the discharger alone).

## Port edits (`-- port:`)

- `LpRogersShephard`: `lpSum`'s dumped conditions (dummy binder `x`, `Nonempty K` under `∀ u`,
  which `grind` cannot instantiate) are replaced by the equivalent `[0 < p, Nonempty K,
  ∀ u, BddAbove …, ∀ u, 0 ≤ h_K u, …]` (`p ≠ 0` and `h_K 0 = 0 → 0 ≤ p` give `0 < p`);
  `rsConstant`'s dummy `∀ n, q ≠ 0` dropped. The old `lpSum_wellDefinedAt` /
  `rsConstant_wellDefinedAt` (stated with `WellDefinedAt`) become `bddAbove_supportFunction`,
  `supportFunction_nonneg`, `rsConstant_conds`, `IsParallelogramAtOrigin.isCompact_zero_mem`, and
  a file-local macro `lp_conds` shared by the three statements.
- Lemmas moved before the definition whose check uses them: `exists_pair_of_mem_Icc`,
  `bddAbove_maximalLength` (sIncreasingrTuples), `omega_ne_zero` (TanArctanSum).
- `Conjecture5_5`: leftover `wd_unfold` removed from the statement proofs.
- The two old `-- tool:` workarounds for `unfold` are reverted to upstream's proofs
  (`unfold S` in ArithmeticSumS, `unfold IsIncreasing₂ sequenceProduct tripleProduct lt₂` in
  sIncreasingrTuples): `unfold` works on these definitions in the new design.

## Findings

1. Conditions under a binder that does not occur in them (`∀ x u, Nonempty K ∧ …`) cannot be
   used by `grind` (no E-matching trigger) nor by `wd_conds`; the generator's dummy binders make
   such conditions (`lpSum`).
2. `grind` still misses casts (`((r : ℝ) : ℂ) ≠ 0`, `(A n : ℚ) ≠ 0`, `0 < (p : ℝ)`, `log q ≠ 0`),
   as in old: `exact_mod_cast`.
3. Lemmas a definition's check needs must precede the definition (old proved the
   `well_defined_iff` after them).

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this:
`sIncreasingrTuples.maximalLength_pow_eventually` (`junk, benign` before: `m ^ b` at `m = 0`).
