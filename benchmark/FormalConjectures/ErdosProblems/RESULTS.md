# Erdős problems in the new design: results

The 702 files of `Archive/benchmark/FormalConjectures/ErdosProblems/`, ported to the new design
(`benchmark/README.md`): the 1898 checks of old (1889 statements and 9 recursive
definitions), and every local definition checked against its explicit conditions where it is
declared. `status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**1180 of the 1898 checks are certified, 718 fail; 27 definitions fail their own check.** Old:
1008 certified, 890 failing. As in old, every failing check is triaged except the asymptotic ones
(527 here, 647 in old), and every old triage verdict of a still-failing check is unchanged (no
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
| 945 `F`, `Erdos945Constant` (and `Erdos945Prop` before `Eventually` was tagged) | `erdos_945`, `variants.constant`, `variants.equivalence` (junk, benign) |
| 990 `rootArgCount` | `variants.hayman` (junk, benign) |
| 1026 `admissibleConstants` (`/ √n` at `n = 0` inside `∀ᶠ`; certified since `Eventually` is tagged) | `erdos_1026`, `variants.lower_bound`, `variants.upper_bound` (junk, benign) |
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

**Since `1f27d161`** (an operation on functions applied to a point is checked at the point):
884 `Erdos884Prop` (`sumDivisorInvPairwiseDifference ≪ 1 + sumDivisorInvConsecutiveDifference`)
is certified; `1 + g` was checked everywhere (`∀ n, n ≠ 0`), now `g x` only eventually. The
re-run of 2026-10-31 changed no other verdict.

## Summary

| Outcome | Checks |
|---|---|
| certified | 1180 |
| triaged failing statements (old verdicts) | 191 |
| untriaged asymptotic statements (as in old) | 527 |
| **failing** | **718** |
| failing definitions (above), all triaged | 27 |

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
   arrive for every `n`). Old behaves the same. Since 2026-10-29 `''`, `Set.InjOn`, `countP` and
   integrals delegate to their domains: 945 lost its false obligation, 507 and 990 now get the
   true, restricted ones (still not discharged automatically).
5. **Discharger gaps**: `wd_conds` and `grind` miss conditions under dummy `∀` binders (433) or
   with binders not determined by the goal (1101), `0 ≤ normSq`, `Nonempty (Fin (n + 1))`.
6. `attribute [well_defined by sorry]` closes only the first goal (`all_goals sorry`); inside
   `first | exact foo (by …) | …` an error of the nested `by` is reported although a later
   alternative exists.

## Context pruning removed, modules (2026-10-29)

Context pruning first kept instances, so `set_option well_defined.pruneContext false` was removed
from every benchmark file; a full run certified `erdos_1004`, its `variants.le_…`,
`erdos_361.asymptotic` and an `erdos_859` variant, but 34 files of all collections got worse:
pruning also dropped hypotheses that share no variable with an obligation but imply it through a
`∀` (a definition's condition `x > 0 → ∀ m, … → well_defined% …` in 206). Pruning was then removed
altogether (obligations keep their whole context) and the repository modulized (every benchmark
file is a module, like upstream). A full run of all collections changed no verdict but one:
`erdos_77` is certified, since `wd_eventually` now also introduces the binders of the context left
in an eventual conjunct (`∀ n ≤ x, 0 < ↑x`), which also keeps 1004 certified. Hand proofs written
for particular obligations were adapted (1048 here; NLSCritical, PrekopaLeindler and two of
miniF2F elsewhere): without pruning, obligations that used to coincide stay apart and come in
another order. No benchmark proof needed a value that Mathlib does not expose (`import all`).

## Tagging `Filter.Tendsto` (2026-10-27)

`Filter.Tendsto f l₁ l₂` is tagged `if [∀ᶠ x in l₁, DefinedAt f x]` (it only depends on `f`
eventually), so the obligations of the function become `∀ᶠ x in atTop, …` instead of `∀ x, …`.
`grind` does not prove `∀ᶠ` goals, so the checks of `Tendsto` statements use the named tactic
`wd_eventually` (pointwise, or past `x ≥ 16` along `atTop` on `ℕ`/`ℝ`). Certified by this: 23
untriaged asymptotic statements (36 ×2, 66, 126, 139, 170 ×2, 239, 302 ×2, 326 ×2, 359 ×2, 373
`of_limit`, 438, 793 ×2, 796, 889 ×2, 1029, 1102 `density_zero_of_P`) and the definition 16
`density_zero`. The other `Tendsto` checks keep failing on obligations that are not eventual
(`Finite`, `BddAbove`, `Nonempty` side conditions, values of sequences such as `↑(a n) ≠ 0`).

## Tagging `Filter.Eventually` (2026-10-28)

`Filter.Eventually p f` is tagged `if [∀ᶠ x in f, DefinedAt p x]`, so the obligations of a
`∀ᶠ x in atTop, P x` concern large `x` only. The checks use `wd_eventually` and, before hand
proofs written for the pointwise obligations, `wd_pointwise`. Certified by this: 29
untriaged asymptotic statements (166, 242 `schinzel_generalization`, 367 `parts.i`, 416 `Erdos`,
445 `heilbronn`, 457 `one_sub`, 47, 5 `hildebrand_maier_measure`, 510 `ruzsa`, 547 and 551
`sufficiently_large`, 587 `nguyen_vu`, 680 ×2, 773, 830 ×3, 867
`coppersmith_phillips_upper_bound`, 886 ×2, 891 `case_k_2`, 933 `mahler`, 94 `regular_ngon`,
943, 961 ×2, 986, 1014 `upper_bound`), 416 `Maier_Pomerance` (`junk, benign` before), and the
definitions 945 `Erdos945Prop` and 1026 `admissibleConstants`. The split of the failing
statements into triaged and untriaged ones is now taken from `benchmark.py triaged erdos`; the
earlier figures counted 10 untriaged asymptotic statements as triaged.

## Tagging the asymptotic notations and `limsup` (2026-10-28)

`Asymptotics.IsBigO`, `IsLittleO`, `IsTheta`, `IsBigOWith` and `IsEquivalent` (`=O[`, `=o[`,
`=Θ[`, `~[`, and the `≪`/`≫` of formal-conjectures) are tagged with `∀ᶠ x in l, DefinedAt f x` for
both functions, `Filter.IsBoundedUnder`/`IsCoboundedUnder` likewise, and `limsup`/`liminf` (and
`blimsup`/`bliminf`) get the condition `∀ᶠ x in f, DefinedAt u x` before their boundedness
conditions. The checks use `wd_eventually` (and `wd_pointwise` before hand proofs). Certified by this: 38
untriaged asymptotic statements (32 ×3, 126 ×2, 142 `lower`, 184 `n_log_n`, 233 ×3, 304 ×4, 359
`isGoodFor_1_asymptotic`, 367 ×3, 392 ×2, 416 `Pillai`, 423 `lower_bound`, 491, 659, 829, 830
`erdos`, 859, 890 `parts.a`, 912 ×3, 945 `lower_bound`, 961
`jutila_ramachandra_shorey_upper_bound`, 1061, 1109 ×4) and 3 `junk, benign` ones (156
`ruzsa_upper_bound`, 160 `better_lower`, 392 `implication`). Most of the remaining asymptotic
failures are side conditions that hold for every argument (`Finite`, `BddAbove`, `Nonempty`),
the boundedness conditions of `limsup`, and values of sequences (`↑(a n) ≠ 0`).

## Tagging `∃ᶠ`, `=ᶠ`, `≤ᶠ`, `limUnder` and `Summable` (2026-10-28)

`Filter.Frequently`, `EventuallyEq`, `EventuallyLE` and `limUnder` need their functions only
eventually, and `Summable f` only cofinitely (questionable, see `Questionable/Mathlib.md`);
`tsum f` still needs `f` everywhere. Certified by this: 4 untriaged asymptotic
statements (367 `k_ge_three_lower`, 829 `mahler` and `stewart`, 987 `log_lower_bound`). Since
the checker no longer re-checks what a condition asks of an argument that is already required
everywhere, and since `1aa86da` no longer re-checks conditions that only delegate to
`DefinedAt`, some obligations of definitions with ported conditions changed shape; their hand
proofs were adapted (263, 270, 409, 50).
