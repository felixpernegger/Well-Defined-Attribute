# Erdős problems in the new design: results

The 702 files of `old/benchmark/FormalConjectures/ErdosProblems/`, ported to the new design
(`new/benchmark/README.md`): the 1898 checks of old (1889 statements and 9 recursive
definitions), and every local definition checked against its explicit conditions where it is
declared. `status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**1100 of the 1898 checks are certified, 798 fail; 30 definitions fail their own check.** Old:
1008 certified, 890 failing. As in old, every failing check is triaged except the asymptotic ones
(593 here, 647 in old), and every old triage verdict of a still-failing check is unchanged (no
bucket changed, none lost). The statements old found false, weaker or stronger than intended, or
missing a hypothesis (the table in the old `RESULTS.md`) keep their verdicts.

The new design includes the pattern-matching fix of 2026-10-26 (`69e9919`), after which old's
Erdős was never re-run; the obligations it exposed (126 `IsMaximalAddFactorsCard`, the `∏` over
`offDiag`; 16 `positive_lower_density`, `(n : EReal) ≠ 0`; 26 `IsWeaklyBehrend`, `atTop.NeBot`;
36 `MaxOverlap`, `Nonempty ℤ`; 1044 `IsAdmissible`, `0 ≤ normSq`) are all proved or triaged.

## Differences from the old design

**Junk moved from statements to definitions.** Where the junk is in a definition (a constant, a
condition independent of the arguments, a function applied under a binder whose guard the checker
does not see), it is reported once, at the definition, which is triaged with the old verdict of
its statements; those statements now pass.

| Definition (failing, triaged) | Statements old → certified (old verdict) |
|---|---|
| 4 `Erdos4For` (`log` for `n ≤ 15`) | `erdos_4`, `variants.rankin` (junk, benign) |
| 5 `limitPointSet` | 10 variants: `banks_freiberg_maynard`, `dense`, `erdos_ricci`, `goldston_pintz_yildirim`, `hildebrand_maier`, `limit_point_set`, `merikoski`, `merikoski_bounded_gaps`, `merikoski_measure`, `pintz` (junk, benign) |
| 16 `positive_lower_density` (and `density_zero` before `Tendsto` was tagged) | `erdos_16` (untriaged), `variant.romanoff` (junk, benign) |
| 214 `k` | `variants.bounds`, `variants.egmrss` (junk, self-refuting) |
| 252 `erdos_252_sum` | `erdos_252` and 8 variants (junk, benign) |
| 373 `S` | `erdos_373`, `variants.maximal_solution` (junk, self-refuting) |
| 521 `Claim` | `erdos_521` (junk, benign) |
| 538 `maxMass` | `erdos_538` (junk, benign) |
| 770 `h` (`m.toNat` at `⊤`) | `parts.i`, `parts.ii` (untriaged), `variants.three`, `Nat.Prime.h_eq_add_one` (junk, benign) |
| 794 `harrisHypergraph` | `variants.harris` (intended truncation) |
| 851 `TwoPowAddSet` (`primeFactors 0`) | `erdos_851` (untriaged) |
| 859 `DivisorSumSet` (`divisors 0`) | `variants.trivial_case` (junk, benign), `variants.positive_density` (untriaged) |
| 884 `Erdos884Prop` (`divisors 0`) | `erdos_884`, `erdos_884_false_of_hardy_littlewood` (junk, benign) |
| 945 `F`, `Erdos945Prop`, `Erdos945Constant` | `erdos_945`, `variants.constant`, `variants.equivalence` (junk, benign) |
| 990 `rootArgCount` | `variants.hayman` (junk, benign) |
| 1026 `admissibleConstants` (`/ √n` at `n = 0` inside `∀ᶠ`) | `erdos_1026`, `variants.lower_bound`, `variants.upper_bound` (junk, benign) |
| 1054 `f` | `parts.i`, `parts.ii` (untriaged), `f_undefined_at_2`, `f_undefined_at_3` (junk, benign) |
| 1145 `Erdos1145Prop` (`nth B 0`) | `erdos_1145` (junk, benign) |
| 1148 `Erdos1148Prop`, `erdos_1148_weaker_prop` | `erdos_1148` (untriaged), `variants.lower_bound`, `variants.weaker` (junk, benign) |

Further failing definitions, whose statements still fail as in old (asymptotic or own junk):
20 `f`, 74 `subgraphEdgeDistsToBipartite` (`ncard` before the `Finite` guard), 101
`numLinesWithFourPointMax` (self-guarding), 152 `f`, 170 `PerfectRuler` (`a₁ - a₀` in `ℕ`, which
never changes the truth value), 497 `kisielewiczFormula` (`Nat.log2 0`), 507 `α`, 1203 `F` (`log k`
at `k = 0, 1` inside `⨆`; old had no verdict, its statements are asymptotic).

**Certified with new proofs** (old: failing; the obligation is now proved at the definition or in
the statement): 74 `erdos_74`, `variants.sqrt` (`χ(G) = ⊤` makes the vertex set infinite), 104
`erdos_104` (lemma `unitCircles_finite`), 119 `parts.i`, `parts.iii`, 152 `erdos_152`,
`variants.square` (lemma `exists_finset_isSidon`), 302 `lower_half`, `lower_five_eighths`,
`upper_nine_tenths`, 987 `parts.i`, `parts.ii`, `finite_distinct_points`, `sqrt_lower_bound`
(`0 ≤ normSq` proved at `A`), 283 `variants.graham` (only `X ≠ 0` is left; old: self-guarding).

**Sorries.** Removed: 156 (`exists_maximalSidonSetIn` proved), 459 `upper_tight` (proved; old's
lone `sorry` closed only the first goal). New, in definitions: 252 `erdos_252_sum` (summability of
`σ k n / n!`), 304 `smallestCollectionTo` (every `a / b < 1` is a sum of distinct unit fractions,
Fibonacci's greedy algorithm), 315 `c₀` (convergence to Vardi's constant). 76 `-- sorry:` reasons
in all (old: 75).

## Summary

| Outcome | Checks |
|---|---|
| certified | 1100 |
| triaged failing statements (old verdicts) | 205 |
| untriaged asymptotic statements (as in old) | 593 |
| **failing** | **798** |
| failing definitions (above), all triaged | 30 |

## Findings about the port and the new design

1. **Junk in definitions is reported once, at the definition** (23 definitions, 54 statements
   certified because of it).
2. **Dumped conditions that are false** make a definition unusable: a body obligation under a
   binder or set-builder (`∀ A, A.Finite` in 74 and 152, `∀ n, n ≠ 0` in 945 and 1054, `a₀ ≤ a₁`
   for all marks in 170) becomes a condition with dummy binders. They were dropped and the junk
   triaged at the definition.
3. **Dumped conditions that do not elaborate or time out**: elided `⋯` (153, 287), missing
   classical instances (16, 85, 489), and nested `well_defined%` conditions thousands of lines long
   (92, 497, 884, 886) were replaced by hand.
4. **Guards the checker does not see**: `Set.image`, `countP`, `Set.InjOn` domains (507, 945,
   990), `Finite` guards after `ncard` (74), and `∀ᶠ n in atTop` (85, 770, 1026: obligations
   arrive for every `n`). Old behaves the same.
5. **Discharger gaps**: `wd_conds` and `grind` miss conditions under dummy `∀` binders (433) or
   with binders not determined by the goal (1101), `0 ≤ normSq`, `Nonempty (Fin (n + 1))`.
6. `attribute [well_defined by sorry]` closes only the first goal (`all_goals sorry`); inside
   `first | exact foo (by …) | …` an error of the nested `by` is reported although a later
   alternative exists.

## Tagging `Filter.Tendsto` (2026-10-27)

`Filter.Tendsto f l₁ l₂` is tagged `if [∀ᶠ x in l₁, DefinedAt f x]` (it only depends on `f`
eventually), so the obligations of the function become `∀ᶠ x in atTop, …` instead of `∀ x, …`.
`grind` does not prove `∀ᶠ` goals, so the checks of `Tendsto` statements use the named tactic
`wd_eventually` (pointwise, or past `x ≥ 16` along `atTop` on `ℕ`/`ℝ`). Certified by this: 23
untriaged asymptotic statements (36 ×2, 66, 126, 139, 170 ×2, 239, 302 ×2, 326 ×2, 359 ×2, 373
`of_limit`, 438, 793 ×2, 796, 889 ×2, 1029, 1102 `density_zero_of_P`) and the definition 16
`density_zero`. The other `Tendsto` checks keep failing on obligations that are not eventual
(`Finite`, `BddAbove`, `Nonempty` side conditions, values of sequences such as `↑(a n) ≠ 0`).
