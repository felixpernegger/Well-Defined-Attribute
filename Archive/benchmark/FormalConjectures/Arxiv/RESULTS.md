# arXiv papers (formal-conjectures): results

The 30 files of `FormalConjectures/Arxiv` (formal-conjectures commit `12eb5ac3`, one subfolder per
arXiv id), one benchmark file each, checked with `prove_well_defined` against the tags of
`WellDefinedOldMathlib`. The main statements are the declarations tagged `category research …` or
`textbook`, 84 of them, plus 5 recursive local definitions certified on their own (`S`,
`firstKindTerm`, `secondKindTerm`, `t`, `Formula.subst`): 89 checks. `wd_discharger` is plain
(`wd_unfold`, `grind`); what it misses is proved per statement in `prove_well_defined X by …`, or
once per local definition in a `well_defined_iff … if … := …` below it. See
`Archive/benchmark/README.md` for the setup; `status.tsv` is the last run.

**71 of the 89 checks succeed** (2 of them through a `sorry` for an evidently true side
condition), **18 fail**, and **every failure is triaged** (a comment above its check).

**No statement is false, vacuous or weaker than intended because of junk.** One statement depends
on a junk value being unreachable: the textbook identity `TanArctanSum.x_succ` would fail at a pole
of the tangent (`A n = 0` makes `x n` the junk `0`, the left side `-1 / (n + 1)` and the right
side `n + 1`). There is no pole: `A n = 0` would make `∏_{k ≤ n} (1 + k²) = B n ^ 2` a square,
which by Cilleruelo (2008) only happens for `n = 3`, where `A 3 = -10` (`A_ne_zero`, sorried).

## Summary

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 37 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` | 0 |
| certified with a hand proof in `prove_well_defined … by` (instances, `positivity`, short proofs) | 16 |
| certified through a hand-proved `well_defined_iff` of a local definition | 16 |
| certified with a `sorry` (`A_ne_zero`, see above, and two consequences) | 2 |
| **certified in total** | **71** |
| `junk, benign`: junk only at degenerate values, in limits, or coinciding with the intended value | 7 |
| `junk, self-refuting`: the junk value falsifies the hypothesis containing it | 11 |
| **failing in total** | **18** |

Local definitions with a hand-proved `well_defined_iff`: `k` (curling number, `if []`: `k = 0`
always fits, `k ≤ S.length`), `directionLift` (`if []`, the division is guarded by the `if`, up to
the cast `ℝ → ℂ`), `maximalLength` (`if []`, via `bddAbove_maximalLength`: pigeonhole for `n ≥ 2`),
`S'` (`if []`), `MultiplicativelyIndependent` (`if [0 < p, 1 < q]`), `finiteAdditiveConvolution`
(`if (n ! : F) ≠ 0`, genuine junk in positive characteristic, never over `ℝ`), `Φ` (`if p ≠ 0`),
`FourProp` (`if []`, as `p ⊞_n q` is monic), `minModulus` (`if n ≠ 0`), `x` (TanArctanSum,
`if A n ≠ 0`), `kernel` and `angleSum` (`if []`). Helper lemmas added (`category API`):
`one_le_secondKindTerm`, `bddAbove_maximalLength`, `nonneg_of_maximalLength_eq_rpow`,
`lpSum_wellDefinedAt`, `rsConstant_wellDefinedAt`, `omega_ne_zero`, `A_ne_zero` (sorried).

## Typical failures

- **`minDegree` without vertices** (7, self-refuting): `G.minDegree` needs `Nonempty V`; on the
  empty graph it is `0`, which falsifies `0 < G.minDegree` (IndependentDomination, both parities)
  and `k ≤ G.minDegree` with `k ≥ 3` (DeanCycles, all 5). Where the graph is `k`-connected
  (`BondyLongestCycles`) `Nonempty V` follows and the checks pass.
- **Division inside the hypothesis that pins it down** (self-refuting): `1 / q` at `q = 0` in
  `hq : 1 / p + 1 / q = 1` leaves `1 / p = 1`, refuted by `1 < p` (LpRogersShephard, 3);
  `2 * 0 - 1 = 0` in `secondKindTerm 0` where `p = 0` is not prime (CunninghamChain).
- **Limits** (benign): `Z t⁻¹` at the isolated singular `t` (and `t = 0`) under `𝓝[>] 0`
  (MicroscopicWeighting, 3); `m ^ b` at `m = 0` under `∀ᶠ` (sIncreasingrTuples); `log N` at
  `N = 0` (TanArctanSum `exceptional_ncard_le`).
- **Junk with the intended value** (benign): `f 0 v + i` wrapping in `Fin (2n + 1)` is the
  intended cyclic shift (Kotzig); `numPrimeFactors G - 2` truncating for `p`-groups, which are
  nilpotent anyway (Conjecture5_5).

## Edits

- `-- ported:` `MvPolynomial.coeff` is no longer a constant in Mathlib v4.35 (AtiyahSutcliffe,
  `p.coeff m` instead); recursive definitions refused by `for body` get explicit conditions as in
  Wikipedia's Gilbreath/Pell: `S` (CurlingNumberConjecture), `firstKindTerm`, `secondKindTerm`
  (`if 1 ≤ p`, with `one_le_secondKindTerm`), `t`, `Formula.subst` (BoxdotConjecture).
- `-- tool:` `unfold S` (ArithmeticSumS) and `unfold tripleProduct lt₂` (sIncreasingrTuples) failed
  on unapplied constants that carry `@[well_defined for body]` (finding 1); dropped, or replaced by
  `delta`. In FirstProof4 the `let c := fun k => …` of `finiteAdditiveConvolution` is inlined
  (finding 2).

## Findings about the checker and the tags

1. **`@[well_defined for body]` broke `unfold f` for an unapplied `f`** (fixed): generating the
   predicate created `f.eq_def` also for non-recursive `f`, and `unfold` then rewrites with it,
   which fails on `List.map f l`. Non-recursive definitions are now unfolded by their value
   (`unfoldDefinitionApp?`, regression in `Regressions.lean`). The two `-- tool:` workarounds
   are no longer needed; the files were not re-run since the fix, so they are kept.
2. **A `let`-bound lambda in a `for body` definition is checked at every argument**, not at its
   uses: `let c := fun k => ∑ ij ∈ antidiagonal k, … (n - ij.2)! …` produced `∀ k, ∀ ij ∈
   antidiagonal k, ij.2 ≤ n ∧ k ≤ n`, which is false, although `c` is only applied to
   `k ∈ range (n + 1)`. `finiteAdditiveConvolution.WellDefinedAt` was unsatisfiable until `c` was
   inlined (FirstProof4).
3. **`grind` misses casts**: `((r : ℝ) : ℂ) ≠ 0` from `r ≠ 0` (AtiyahSutcliffe), `log (q : ℝ) ≠ 0`
   from `2 ≤ q` (Furstenberg), `↑n = 0 → 0 ≤ e` from `1 < n` (the `rpow` side condition,
   sIncreasingrTuples, Books' `waldschmidt`); `exact_mod_cast` / `norm_cast at h; omega` close them.
4. **Context pruning drops instance binders**: all files set `well_defined.pruneContext false`.
5. Suggested shared changes: the tag of `SimpleGraph.indepDominationNumber` (`∃ D, IsIndepDominating
   D`) holds for every finite graph (a maximal independent set dominates; proved by hand in
   IndependentDomination), so a `well_defined_iff … if []` under `[Fintype α]` in the mirror would
   save the proof; likewise `BddAbove G.cycleLengths` for finite graphs
   (`IsTrail.length_le_card_edgeFinset`, BondyLongestCycles). Recurring leaves that a named tactic
   could cover: `Fintype.card_ne_zero`, `Set.toFinite _`, `MeasureTheory.measure_ne_top`,
   `Nonempty V` from `k < Fintype.card V`.
