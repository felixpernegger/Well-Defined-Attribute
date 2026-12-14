# Erdős problems: results

The 702 files of `benchmark/FormalConjectures/ErdosProblems/` (source, setup and markers:
`benchmark/README.md`): 1898 checks (1889 statements and 9 recursive definitions), and every local
definition checked against its explicit conditions where it is declared. `status.tsv` is the last
run (per file; `python3 scripts/benchmark.py run erdos`), `triage.tsv` lists every unsolved
obligation.

**1180 of the 1898 checks are certified, 718 fail; 27 definitions fail their own check.** Every
failing check is triaged except the asymptotic ones (527). No triaged statement is shown false by
junk; the statements that are false, weaker or stronger than intended, or missing a hypothesis are
in the table below.

The checks include the pattern-matching fix of 2026-10-26 (`69e9919`: an argument whose type
matches the parameter only up to unfolding, e.g. `![…] : Fin 3 → ℂ` at `ZMod 3 → ℂ`, no longer
drops its obligation). The obligations it exposed (126 `IsMaximalAddFactorsCard`, the `∏` over
`offDiag`; 16 `positive_lower_density`, `(n : EReal) ≠ 0`; 26 `IsWeaklyBehrend`, `atTop.NeBot`;
36 `MaxOverlap`, `Nonempty ℤ`; 1044 `IsAdmissible`, `0 ≤ normSq`) are all proved or triaged.

## Statements weaker or stronger than intended

| Problem | What | |
|---|---|---|
| `lambert_series_eq_num_divisor_sum` (1049) | `∑' 1/(t^n - 1) = ∑' d(n)/t^n` for every `t : ℚ`; the Lambert series identity needs `|t| > 1` (the problem has `t > 1`). For `|t| ≤ 1` it still holds, only by junk: both series diverge (`tsum = 0`), or the terms are `1/0 = 0`. A hypothesis is missing. | missing hypothesis |
| `erdos_312` (open) | `a : Fin n → ℕ` allows `a i = 0` with `(0 : ℝ)⁻¹ = 0`. Padding a multiset with zeros changes no (sub)sum, so `n ≥ N₀` ("sufficiently large") is vacuous: the statement claims the bound for *every* finite multiset with `∑ 1/a > K`, a stronger claim, which may change the answer. Needs `∀ i, 0 < a i`. | missing hypothesis† |
| `erdos_321.variants.lower` | `k ≤ log^[k] N` does not force the intermediate iterates to be `> 1` (`upper` asks for that): `log x = log |x|`, so e.g. `k = 7`, `log^[3] N ∈ (e, e^(1+e^-1097))` gives `log^[6] N < -1097`, `log^[7] N ≈ 7.0003`. Then a factor of the product is negative and the bound holds trivially. | missing hypothesis† |
| `erdos_1051` | `GrowthCondition a := liminf (a n ^ (1/2^n)) > 1` in `ℝ`: for `a n ^ (1/2^n) → ∞` the `liminf` is junk `0`, so the fastest sequences (informally `liminf = ∞ > 1`, e.g. `a n = 2^(n 2^n)`) are excluded; only `rapid_growth` covers them. | weaker than intended† |
| `erdos_195.variants.leq_5_bound`, `leq_4_bound` | `5 ≥ sSup S`: `sSup S = 0` for an unbounded `S ⊆ ℕ`, so the statement does not imply that `S` is bounded, which the informal bound says. (`S` is bounded, so it is true either way.) | weaker than intended† |
| `erdos_503` and 4 variants | maxima of `A.ncard` over isosceles sets: an infinite isosceles set would count as `0`, so the statements do not rule them out. (They do not exist.) | weaker than intended† |

† the junk fact used (`sSup` of an unbounded `S ⊆ ℕ` is `0`; `ncard` of an infinite set is `0`;
`(0 : ℝ)⁻¹ = 0`; `log (-x) = log x`; `¬ GrowthCondition (2 ^ (n * 2 ^ n))`) is checked in Lean.

## Failing definitions

**Junk in definitions is reported once, at the definition.** Where the junk is in a definition (a
constant, a condition independent of the arguments, a function applied under a binder whose guard
the checker does not see), the definition fails its own check and carries the triage verdict; the
statements using it pass.

| Definition (failing, triaged) | Statements certified because of it (verdict of the junk) |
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

Further failing definitions, whose statements still fail (asymptotic or own junk): 20 `f`, 74
`subgraphEdgeDistsToBipartite` (`ncard` before the `Finite` guard), 101 `numLinesWithFourPointMax`
(self-guarding), 152 `f`, 170 `PerfectRuler` (`a₁ - a₀` in `ℕ`, which never changes the truth
value), 497 `kisielewiczFormula` (`Nat.log2 0`), 507 `α`, 1203 `F` (`log k` at `k = 0, 1` inside
`⨆`; its statements are asymptotic and untriaged).

**Certified with proofs at the definition or in the statement**: 74 `erdos_74`, `variants.sqrt`
(`χ(G) = ⊤` makes the vertex set infinite), 104 `erdos_104` (lemma `unitCircles_finite`), 119
`parts.i`, `parts.iii`, 152 `erdos_152`, `variants.square` (lemma `exists_finset_isSidon`), 302
`lower_half`, `lower_five_eighths`, `upper_nine_tenths`, 987 `parts.i`, `parts.ii`,
`finite_distinct_points`, `sqrt_lower_bound` (`0 ≤ normSq` proved at `A`), 283 `variants.graham`
(only `X ≠ 0` is left; the check was self-guarding).

**Sorries.** 76 `-- sorry:` reasons in all, for side conditions that are evidently true but not
short: summability of series (`φ n / 2^n`, `1 / fib (2^k)`, Lambert-type series, `1 / (p log p)`
over primitive sets (164), irrationality-sequence series (258, 263, 264, 269, 270), `σ k n / n!`
in the definition `erdos_252_sum`, convergence to Vardi's constant in the definition `c₀` of 315),
finiteness (interval representations, components of polynomial sublevel sets, critical edge sets,
supports of cycle-length sums (65), Frobenius/Schur unrepresentable sets (434), circles through 3
points (506), totient fibres (821)), existence (maximal Sidon sets, Dirichlet primes, `Nat.nth` of
infinite sets, Erdős–Szekeres (107), injective colourings (160), multicolour Ramsey (183),
maximal triangle-free supergraphs (619), greedy list colourings (753), Jacobsthal's bound (970),
hypergraphs without `k`-matchings (1020), `k!` in the set of 1063, every `a / b < 1` as a sum of
distinct unit fractions in the definition `smallestCollectionTo` of 304 (Fibonacci's greedy
algorithm)) and Neumann's lemma for coset covers (274). 156 `exists_maximalSidonSetIn` and 459
`upper_tight` are proved.

An operation on functions applied to a point is checked at the point: 884 `Erdos884Prop`
(`sumDivisorInvPairwiseDifference ≪ 1 + sumDivisorInvConsecutiveDifference`) is certified, since
`1 + g` is checked at `g x` only eventually.

## Summary

| Outcome | Checks |
|---|---|
| certified | 1180 |
| triaged failing statements | 191 |
| untriaged asymptotic statements | 527 |
| **failing** | **718** |
| failing definitions (above), all triaged | 27 |

"Asymptotic" is a syntactic label (`benchmark.py buckets`): the statement's text before `:=`
contains `atTop`, `Tendsto`, `=O`, `≪`, `limsup`, `∀ᶠ` or "density". It is not checked that the
failing obligations lie inside the limit, and it misses limits inside definitions (785, 945, 1026,
1145; also 5, 61 have junk only under `atTop`).

## Typical benign junk

- division or `log` at `n = 0`, `1` inside a limit, `limsup`, `=O`, density (the bulk);
- the `n = 0` term of a series is junk `0`, while the informal sum starts at `n = 1`
  (`1 / fib 0`, `σ 1 0`, `μ 0 ^ 2 * 0`);
- junk that coincides with the intended value: `extremalNumber` diameter checks written as
  `≠ 2` (742), `dist a b * sin (∡ a b c) = 0` for `a = b` (189);
- self-refuting junk: `maxPrimeFac 0 = 0`, `maxPrimeFac 1 = 1` are never prime (649), `n 0 = 0`
  makes a ratio hypothesis `c ≤ n 1 / 0 = 0` false (267).

## Borderline verdicts

- **Certified via sorried lemmas:** `erdos_138.variants.prime`, `.upper` and
  `erdos_107.ersz_bounds` are certified with lemmas of their files (`monoAP_guarantee_set_nonempty`,
  van der Waerden; `nonempty_cardSet`, Erdős–Szekeres) that are themselves stated with `sorry`.
- **268 (`junk, benign`)**: with `0 ∈ A` the junk terms `1/0 = 0` make the formal set the intended
  one plus translates; the statement only asks for nonempty interior, which the intended set
  already has, so it is weaker only in principle.
- **507 `lower`/`upper` (`junk, benign`)**: the `BddAbove` obligation is true but not proved (said
  in the comment).

## Findings about the checker and the tags

1. **Junk in definitions is reported once, at the definition** (23 definitions, 54 statements
   certified because of it).
2. **Conditions that are false for every argument make a definition unusable**: a body obligation
   under a binder or set-builder (`∀ A, A.Finite` in 74 and 152, `∀ n, n ≠ 0` in 945 and 1054,
   `a₀ ≤ a₁` for all marks in 170) becomes a condition with dummy binders. Such conditions are
   left out and the junk is triaged at the definition. Conditions that do not elaborate or time
   out (elided `⋯` in 153, 287; missing classical instances in 16, 85, 489; nested `well_defined%`
   conditions thousands of lines long in 92, 497, 884, 886) are replaced by hand.
3. **Asymptotic contexts.** Where a failing obligation is inside a limit, the checker demands it
   for all arguments where only eventual ones matter, unless the operation delegates it to
   `DefinedAt` (sections below). A function passed as an argument must be well defined everywhere
   unless the operation delegates it (5, `limitPointSet`).
4. **Guards the checker does not see**: `Set.image`, `countP`, `Set.InjOn` domains (507, 945, 990),
   `Finite` guards after `ncard` in a set-builder (74), and `∀ᶠ n in atTop` (85, 770, 1026:
   obligations arrive for every `n`). `''`, `Set.InjOn`, `countP` and integrals delegate to their
   domains: 945 has no false obligation, 507 and 990 get the true, restricted ones (not
   discharged automatically).
5. **Overtagging fixed: complete lattices.** `sSup`, `sInf`, `iSup`, `iInf`, `limsup`, `liminf`
   are total on `ℕ∞`, `ℝ≥0∞`, `EReal` (Erdős 28: `limsup` in `ℕ∞`).
6. **Overtagging left:** `⨆`/`sSup` on `ℕ` still require `Nonempty` (`⨆ ∅ = 0 = ⊥` is
   meaningful, 647, 1084, 1085); `girth` requires `¬IsAcyclic` (`⊤` for forests is the convention,
   108, 705); `Nat.Weird` (and `Abundant`, `Deficient`) require `n ≠ 0`, but `Weird 0` is simply
   false (470). `ℕ` division is tagged `d ∣ n`; all `intended truncation` verdicts (`n / 2`,
   `n^2 / 4`, `m / 2`) come from it.
7. **Named tactics** (`WellDefinedBenchmark.lean`): `wd_erdos` for clique and independence numbers
   of finite graphs, `Nat.nth Nat.Prime`, densities relative to `univ`, products of positive
   factors, `NeZero`, monic polynomials, primes, `φ n ≤ n`; `wd_free_bot` for `H.Free ⊥` (graphs
   with an edge); with `wd_arith` and `wd_lt_tactics`. `wd_discharger` itself stays `grind`.
8. **Discharger gaps**: `wd_conds` and `grind` miss conditions under dummy `∀` binders (433) or
   with binders not determined by the goal (1101), `0 ≤ normSq`, `Nonempty (Fin (n + 1))`. `omega`
   misses `1 < k + 1` from `Fin` numerals inside a `Condition` (283); `norm_num; omega` works, so
   some instance path for `+` or `1` is not reducible.
9. **Self-guarding** (`0 < addOrderOf`-style idioms, `0 < P.natDegree`, 351, 1150, 283), as in
   miniF2F and LeanTriathlon.
10. **`Fin` numerals wrap**: `1 : Fin (k + 1)` is `0` for `k = 0` (306), harmless there.
11. **`answer(sorry)` placeholders** produce obligations about `sorry` (857, `sorry k n ≠ 0`).
12. **`plausible` does not help**: nearly all obligations are about `Finset`s, sets, reals or
    custom predicates without `Testable` instances.
13. **Tactic pitfalls.** `attribute [well_defined by sorry]` closes only the first goal (use
    `all_goals sorry`). Inside `first | exact foo (by …) | …` an error of the nested `by` is
    reported although a later alternative exists. `wd_split` turns `Module.rank … < ℵ₀` into
    `≤ ∧ ¬≥`, which `wd_lt_tactics` then misses (209), and acts only on the main goal (use
    `all_goals try wd_split`). Elaboration errors of `have h := term` or postponed `‹_›`
    alternatives are logged, not thrown, so `first | …` does not fall through.
14. **Certificate timeout (1048 `diam_gt_two_sub_sq`).** Once a `by` block closes the remaining
    goals, building the certificate from the discharger's proofs exceeds the heartbeat limit, even
    with `by all_goals sorry` and at 400000 heartbeats; without `by` it fails normally. Workaround
    (`-- tool:`): `set_option well_defined.autoDischarge false in`, all 6 obligations by hand.
15. **Candidates for named tactics** (side conditions proved by hand several times): `↑x ≠ 0` /
    `0 < ↑x` from `2 ≤ n`, `x ∈ s ⊆ Icc 1 N`, primality, `StrictMono` with positive start or
    `IsCycle` (46, 57, 65, 206, 242, 283, 287, 307, 313, 319, 377); `Nonempty`/`BddAbove` of
    `sSup {#A | A ⊆ Icc 1 N, …}` via `∅`/`⊥` witnesses and `card_le_card` (56, 90, 150, 272, 321,
    650); finiteness of subsets of finite sets and of sign-vector sets (395, 498, 757, 847);
    `∏ i ∈ Icc a b, (n + i) ≠ 0` without a cast (930, 931); `Irreducible.ne_zero`,
    `Polynomial.map_monic_ne_zero` (978, 1041); `(completeGraph (Fin r)).Free ⊥` for variable
    `r ≥ 2` (1079); `¬IsAcyclic` from `chromaticNumber ≥ 3` (751); `1 < n` in `ℕ+` from `2 < n`
    (422); `0 ∉ s` for parts of a `Finpartition` (316, 538); `IsOfFinOrder (q : ZMod p)` for
    `0 < q < p` (985); `normSq ≥ 0` behind a level set; `Set.Finite.sub`.
16. **Lemma order:** a statement may need a lemma of its own file that is declared after it
    (107: `nonempty_cardSet`, so `erdos_107` uses a `sorry` instead).
17. **Modules.** Every benchmark file is a module, and obligations keep their whole context (an
    obligation can follow from a hypothesis that shares no variable with it only through a `∀`,
    e.g. a definition's condition `x > 0 → ∀ m, … → well_defined% …` in 206). `wd_eventually` also
    introduces the binders of the context left in an eventual conjunct (`∀ n ≤ x, 0 < ↑x`), which
    certifies `erdos_77` and `erdos_1004`. No benchmark proof needs a value that Mathlib does not
    expose (`import all`).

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
statements into triaged and untriaged ones is taken from `benchmark.py triaged erdos`.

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
`DefinedAt`, the obligations of some definitions with explicit conditions are smaller; their hand
proofs (263, 270, 409, 50) are adapted to that.
