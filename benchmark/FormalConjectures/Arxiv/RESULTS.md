# arXiv papers: results

The 30 files of `benchmark/FormalConjectures/Arxiv/` (one subfolder per arXiv id; source, setup and
markers: `benchmark/README.md`; formal-conjectures commit `12eb5ac3`): 89 statement checks (84 main
statements and the 5 recursive local definitions `S`, `firstKindTerm`, `secondKindTerm`, `t`,
`Formula.subst`), and 73 local definitions checked against their explicit conditions where they are
declared. The statements are the declarations tagged `category research …` or `textbook`.
`status.tsv` is the last run (`python3 scripts/benchmark.py run arxiv`).

**72 of the 89 statements are certified (2 through a `sorry`), 17 fail; no definition fails its
own check; every failure is triaged.** No statement is false, vacuous or weaker than intended
because of junk. One statement depends on a junk value being unreachable: the textbook identity
`TanArctanSum.x_succ` would fail at a pole of the tangent (`A n = 0` makes `x n` the junk `0`, the
left side `-1 / (n + 1)` and the right side `n + 1`). There is no pole: `A n = 0` would make
`∏_{k ≤ n} (1 + k²) = B n ^ 2` a square, which by Cilleruelo (2008) only happens for `n = 3`, where
`A 3 = -10` (`A_ne_zero`, sorried; `x_succ` and `x_eq_tan_sum_arctan` rest on it).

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

Local definitions with explicit conditions, whose proofs are the `by` blocks of their
`@[well_defined …]`: `k` (curling number, `if []`: `k = 0` always fits, `k ≤ S.length`),
`directionLift` (`if []`, the division is guarded by the `if`, up to the cast `ℝ → ℂ`),
`maximalLength` (`if []`, via `bddAbove_maximalLength`: pigeonhole for `n ≥ 2`), `S'` (`if []`),
`MultiplicativelyIndependent` (`if [0 < p, 1 < q]`), `finiteAdditiveConvolution`
(`if (n ! : F) ≠ 0`, genuine junk in positive characteristic, never over `ℝ`), `Φ` (`if p ≠ 0`),
`FourProp` (`if []`, as `p ⊞_n q` is monic), `minModulus` (`if n ≠ 0`), `x` (TanArctanSum,
`if A n ≠ 0`), `kernel` and `angleSum` (`if []`). Helper lemmas (`category API`):
`one_le_secondKindTerm`, `bddAbove_maximalLength`, `nonneg_of_maximalLength_eq_rpow`,
`omega_ne_zero`, `A_ne_zero` (sorried).

## Typical failures

- **`minDegree` without vertices** (7, self-refuting): `G.minDegree` needs `Nonempty V`; on the
  empty graph it is `0`, which falsifies `0 < G.minDegree` (IndependentDomination, both parities)
  and `k ≤ G.minDegree` with `k ≥ 3` (DeanCycles, all 5). Where the graph is `k`-connected
  (`BondyLongestCycles`) `Nonempty V` follows and the checks pass.
- **Division inside the hypothesis that pins it down** (self-refuting): `1 / q` at `q = 0` in
  `hq : 1 / p + 1 / q = 1` leaves `1 / p = 1`, refuted by `1 < p` (LpRogersShephard, 3);
  `2 * 0 - 1 = 0` in `secondKindTerm 0` where `p = 0` is not prime (CunninghamChain).
- **Limits** (benign): `Z t⁻¹` at the isolated singular `t` (and `t = 0`) under `𝓝[>] 0`
  (MicroscopicWeighting, 3); `log N` at `N = 0` (TanArctanSum `exceptional_ncard_le`).
- **Junk with the intended value** (benign): `f 0 v + i` wrapping in `Fin (2n + 1)` is the
  intended cyclic shift (Kotzig); `numPrimeFactors G - 2` truncating for `p`-groups, which are
  nilpotent anyway (Conjecture5_5).

## Notes on the checks

- `LpRogersShephard`: `lpSum` has the conditions `[0 < p, Nonempty K, ∀ u, BddAbove …,
  ∀ u, 0 ≤ h_K u, …]` (`p ≠ 0` and `h_K 0 = 0 → 0 ≤ p` give `0 < p`), proved by the lemmas
  `bddAbove_supportFunction`, `supportFunction_nonneg`, `rsConstant_conds`,
  `IsParallelogramAtOrigin.isCompact_zero_mem` and a file-local macro `lp_conds` shared by the three
  statements.
- Lemmas that a definition's check needs must precede the definition: `exists_pair_of_mem_Icc`,
  `bddAbove_maximalLength` (sIncreasingrTuples), `omega_ne_zero` (TanArctanSum).
- `unfold` works on the local definitions (`unfold S` in ArithmeticSumS,
  `unfold IsIncreasing₂ sequenceProduct tripleProduct lt₂` in sIncreasingrTuples).
- `MvPolynomial.coeff` is no longer a constant in Mathlib v4.35 (AtiyahSutcliffe, `p.coeff m`
  instead).
- In FirstProof4 the `let c := fun k => …` of `finiteAdditiveConvolution` is inlined. Since a `let`
  value is checked at its uses, under their guards, this is no longer necessary for the check
  (`c` is only applied to `k ∈ range (n + 1)`).

## Findings about the checker and the tags

1. Conditions under a binder that does not occur in them (`∀ x u, Nonempty K ∧ …`) cannot be
   used by `grind` (no E-matching trigger) nor by `wd_conds`.
2. **`grind` misses casts**: `((r : ℝ) : ℂ) ≠ 0` from `r ≠ 0` (AtiyahSutcliffe), `log (q : ℝ) ≠ 0`
   from `2 ≤ q` (Furstenberg), `↑n = 0 → 0 ≤ e` from `1 < n` (the `rpow` side condition,
   sIncreasingrTuples, Books' `waldschmidt`), `(A n : ℚ) ≠ 0`, `0 < (p : ℝ)`; `exact_mod_cast` /
   `norm_cast at h; omega` close them.
3. Suggested shared changes: the tag of `SimpleGraph.indepDominationNumber` (`∃ D, IsIndepDominating
   D`) holds for every finite graph (a maximal independent set dominates; proved by hand in
   IndependentDomination), so an `if []` tag under `[Fintype α]` in the mirror would save the
   proof; likewise `BddAbove G.cycleLengths` for finite graphs (`IsTrail.length_le_card_edgeFinset`,
   BondyLongestCycles). Recurring leaves that a named tactic could cover: `Fintype.card_ne_zero`,
   `Set.toFinite _`, `MeasureTheory.measure_ne_top`, `Nonempty V` from `k < Fintype.card V`.

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this:
`sIncreasingrTuples.maximalLength_pow_eventually` (`junk, benign` before: `m ^ b` at `m = 0`).
