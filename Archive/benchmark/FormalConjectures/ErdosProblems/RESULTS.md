# Erdős problems (formal-conjectures): results

The 702 files of `FormalConjectures/ErdosProblems` (formal-conjectures commit `12eb5ac3`), one
benchmark file each, checked with `prove_well_defined` against the tags of `WellDefinedOldMathlib`
(Mathlib, core, the vendored `FormalConjecturesForMathlib`). The main statements are the
declarations tagged `category research …` or `textbook`, 1889 of them, plus 9 recursive local
definitions certified on their own: 1898 checks. See `Archive/benchmark/README.md` for the setup;
`status.tsv` is the last run (per file), `triage.tsv` lists every unsolved obligation.

**Not re-run since the pattern-matching fix of 2026-10-26** (`69e9919`: an argument whose type
matches the parameter only up to unfolding, e.g. `![…] : Fin 3 → ℂ` at `ZMod 3 → ℂ`, dropped its
obligation). The fix only adds obligations, so a re-run may show failures that are not listed here.

**1008 of the 1898 checks succeed** (72 of them with a `sorry` for an evidently true side
condition), **890 fail**. Every non-asymptotic failure is triaged: first those with an obligation
without hypotheses in context (priority 1, 46 files) and a random 10% sample of the rest (40
theorems), then the remaining 351 (by three subagents, 2026-10-25, each verdict with a comment or a
proof; the JUNK verdicts rechecked by hand). 243 failing statements carry a triage comment; **the
647 untriaged ones are all asymptotic**.

**No triaged statement is shown false by junk.** Six statement groups are weaker or stronger than
intended, or true only by junk:

| Problem | What | |
|---|---|---|
| `lambert_series_eq_num_divisor_sum` (1049) | `∑' 1/(t^n - 1) = ∑' d(n)/t^n` for every `t : ℚ`; the Lambert series identity needs `|t| > 1` (the problem has `t > 1`). For `|t| ≤ 1` it still holds, only by junk: both series diverge (`tsum = 0`), or the terms are `1/0 = 0`. A hypothesis is missing. | missing hypothesis |
| `erdos_312` (open) | `a : Fin n → ℕ` allows `a i = 0` with `(0 : ℝ)⁻¹ = 0`. Padding a multiset with zeros changes no (sub)sum, so `n ≥ N₀` ("sufficiently large") is vacuous: the statement claims the bound for *every* finite multiset with `∑ 1/a > K`, a stronger claim, which may change the answer. Needs `∀ i, 0 < a i`. | missing hypothesis† |
| `erdos_321.variants.lower` | `k ≤ log^[k] N` does not force the intermediate iterates to be `> 1` (`upper` asks for that): `log x = log |x|`, so e.g. `k = 7`, `log^[3] N ∈ (e, e^(1+e^-1097))` gives `log^[6] N < -1097`, `log^[7] N ≈ 7.0003`. Then a factor of the product is negative and the bound holds trivially. | missing hypothesis† |
| `erdos_1051` | `GrowthCondition a := liminf (a n ^ (1/2^n)) > 1` in `ℝ`: for `a n ^ (1/2^n) → ∞` the `liminf` is junk `0`, so the fastest sequences (informally `liminf = ∞ > 1`, e.g. `a n = 2^(n 2^n)`) are excluded; only `rapid_growth` covers them. | weaker than intended† |
| `erdos_195.variants.leq_5_bound`, `leq_4_bound` | `5 ≥ sSup S`: `sSup S = 0` for an unbounded `S ⊆ ℕ`, so the statement does not imply that `S` is bounded, which the informal bound says. (`S` is bounded, so it is true either way.) | weaker than intended† |
| `erdos_503` and 4 variants | maxima of `A.ncard` over isosceles sets: an infinite isosceles set would count as `0`, so the statements do not rule them out. (They do not exist.) | weaker than intended† |

† the junk fact used (`sSup` of an unbounded `S ⊆ ℕ` is `0`; `ncard` of an infinite set is `0`;
`(0 : ℝ)⁻¹ = 0`; `log (-x) = log x`; `¬ GrowthCondition (2 ^ (n * 2 ^ n))`) checked in Lean.

## Summary

| Outcome | Statements |
|---|---|
| certified by `wd_discharger` alone (`wd_unfold`, `grind`) | 612 |
| certified with the named tactics of `Archive/WellDefinedOldBenchmark.lean` (`wd_lt_tactics`, `wd_erdos`, `wd_arith`, `wd_free_bot`, `wd_leaves`, `wd_split`) | 180 |
| certified with a hand proof (often after the named tactics) | 144 |
| certified with a `sorry` (evidently true side condition, reason in the file) | 72 |
| **certified in total** | **1008** |
| `junk, benign`: junk only at degenerate values or coinciding with the intended value | 162 |
| `intended truncation`: `ℕ` division meant as floor | 37 |
| `junk, self-refuting`: the junk value falsifies the hypothesis containing it | 22 |
| `JUNK, weaker than intended` / `missing hypothesis` (table above) | 11 |
| `self-guarding` (incl. one in the conclusion) | 7 |
| `junk, benign (overtagging)` | 3 |
| `junk, degenerate` | 1 |
| untriaged, asymptotic statement (`atTop`, `Tendsto`, `=O`, `≪`, `limsup`, `∀ᶠ`, density) | 647 |
| **failing in total** | **890** |

The last 351 non-asymptotic failures: 155 had true obligations missed by the discharger, now proved
(22 with the named tactics alone), 33 more with a `sorry`; 103 benign junk instances, 34 intended
truncations, 19 self-refuting, 2 self-guarding, 2 overtagging, and the three new JUNK findings
(312, 321, 1051). No misformalization, nothing unresolved. Asymptotic statements were neither
triaged nor sampled. "Asymptotic" is a syntactic label (`benchmark.py buckets`): the statement's
text before `:=` contains `atTop`, `Tendsto`, `=O`, `≪`, `limsup`, `∀ᶠ` or "density"; it is not
checked that the failing obligations lie inside the limit. It misses limits inside definitions
(785, 945, 1026, 1145; also 5, 61 have junk only under `atTop`). A bug of `asymptotic()`, now
fixed, cut the statement at its first `:=`, which may be a named argument `(T := 1)` or a `let`, and
ignored `type_of%`: 15 failing statements (16, 160, 392, 416 ×3, 507 ×2, 538, 857, 996 ×2, 1002,
1063, 1139) were labelled non-asymptotic and are triaged anyway. 25 of the 243 triaged statements
are asymptotic. Of the 647, only 135 fail solely on obligations of the shape
`≠ 0`, `0 < …`, `≤` (typically junk at small `n`, which a limit cannot see); 405 have an obligation
behind a local definition, not inspected.

## Typical benign junk

- division or `log` at `n = 0`, `1` inside a limit, `limsup`, `=O`, density (the bulk);
- the `n = 0` term of a series is junk `0`, while the informal sum starts at `n = 1`
  (`1 / fib 0`, `σ 1 0`, `μ 0 ^ 2 * 0`);
- junk that coincides with the intended value: `extremalNumber` diameter checks written as
  `≠ 2` (742), `dist a b * sin (∡ a b c) = 0` for `a = b` (189);
- self-refuting junk: `maxPrimeFac 0 = 0`, `maxPrimeFac 1 = 1` are never prime (649), `n 0 = 0`
  makes a ratio hypothesis `c ≤ n 1 / 0 = 0` false (267).

## Findings about the checker and the tags

1. **Context pruning drops instance binders** (seen in LeanTriathlon): obligations lost
   `[Fintype V]`, which finiteness proofs need. All Erdős files set
   `well_defined.pruneContext false`.
2. **Asymptotic contexts.** 647 of the untriaged failures are in statements containing
   `Tendsto … atTop`, `=O[atTop]`, `≪`, `limsup`, `∀ᶠ` (syntactic label, see above). Where the
   failing obligation is inside such a limit, the checker demands it for all arguments, where only
   eventual ones matter. Likewise a function passed as an argument must be
   well defined everywhere, even if only its behaviour along `atTop` is used (5,
   `limitPointSet`). Eventual obligations would remove most of this noise.
3. **Overtagging fixed: complete lattices.** `sSup`, `sInf`, `iSup`, `iInf`, `limsup`, `liminf` were
   tagged with conditional-completeness conditions that also fired on `ℕ∞`, `ℝ≥0∞`, `EReal`
   (Erdős 28: `limsup` in `ℕ∞`). They are total on these types now
   (`Archive/Questionable/Overtagging.md`).
4. **Overtagging left:** `⨆`/`sSup` on `ℕ` still require `Nonempty` (`⨆ ∅ = 0 = ⊥` is
   meaningful, 647, 1084, 1085); `girth` requires `¬IsAcyclic` (`⊤` for forests is the convention,
   108, 705); `Nat.Weird` (and `Abundant`, `Deficient`) require `n ≠ 0`, but `Weird 0` is simply
   false (470). `ℕ` division is tagged `d ∣ n`; all 37 `intended truncation` verdicts (`n / 2`,
   `n^2 / 4`, `m / 2`) come from it.
5. **Named tactics** (`Archive/WellDefinedOldBenchmark.lean`, called explicitly in
   `prove_well_defined … by`; `wd_discharger` itself stays `wd_unfold` and `grind`): `wd_erdos` for
   clique and independence numbers of finite graphs, `Nat.nth Nat.Prime`, densities relative to
   `univ`, products of positive factors, `NeZero`, monic polynomials, primes, `φ n ≤ n`;
   `wd_free_bot` for `H.Free ⊥` (graphs with an edge); with `wd_arith` and `wd_lt_tactics`, 158
   statements. They were discharger extensions in the first runs; hand proofs that those
   extensions had made dead code (in 418, 509, 686, 1048, 1064) are replaced by the tactic.
6. **`plausible` does not help.** The plan used it to find refutable obligations; nearly all
   obligations are about `Finset`s, sets, reals or custom predicates without `Testable` instances
   (`untestable`), so the pass was dropped and replaced by the structural priority above
   (`benchmark.py refute` remains).
7. **Self-guarding** again (`0 < addOrderOf`-style idioms, `0 < P.natDegree`, 351, 1150, 283),
   as in miniF2F and LeanTriathlon.
8. **`Fin` numerals wrap**: `1 : Fin (k + 1)` is `0` for `k = 0` (306), harmless there.
9. **Names with `'`**: the failure regexes of the scripts truncated `erdos_158.variants.isSidon'`,
   which was counted as certified (821 instead of 820); fixed.
10. **Functions under binders are checked everywhere.** A lambda passed to `f '' s`, `Set.InjOn f s`,
    `Finset.image f s`, `countP` or a `do` coercion must be well defined at every argument, not
    only at members of `s` (321 `R`, 538 `maxMass`, 443, 945 `τ` at `0`, 990 `arg` at `0`, 316).
    Likewise `ncard` in a set-builder is checked before a `Finite` conjunct that follows it (74).
11. **`answer(sorry)` placeholders** produce obligations about `sorry` (857, `sorry k n ≠ 0`).
12. **Certificate timeout (1048 `diam_gt_two_sub_sq`).** Once a `by` block closes the remaining
    goals, building the certificate from the discharger's proofs exceeds the heartbeat limit, even
    with `by all_goals sorry` and at 400000 heartbeats; without `by` it fails normally. Workaround
    (`-- tool:`): `set_option well_defined.autoDischarge false in`, all 6 obligations by hand.
13. **Tactic pitfalls.** `wd_split` turns `Module.rank … < ℵ₀` into `≤ ∧ ¬≥`, which
    `wd_lt_tactics` then misses (209), and acts only on the main goal (use
    `all_goals try wd_split`). Elaboration errors of `have h := term` or postponed `‹_›`
    alternatives are logged, not thrown, so `first | …` does not fall through. A continuation line
    starting with `(` at column 4 inside `prove_well_defined … by` ends the command.
14. **Candidates for named tactics** (side conditions proved by hand several times): `↑x ≠ 0` /
    `0 < ↑x` from `2 ≤ n`, `x ∈ s ⊆ Icc 1 N`, primality, `StrictMono` with positive start or
    `IsCycle` (46, 57, 65, 206, 242, 283, 287, 307, 313, 319, 377); `Nonempty`/`BddAbove` of
    `sSup {#A | A ⊆ Icc 1 N, …}` via `∅`/`⊥` witnesses and `card_le_card` (56, 90, 150, 272, 321,
    650); finiteness of subsets of finite sets and of sign-vector sets (395, 498, 757, 847);
    `∏ i ∈ Icc a b, (n + i) ≠ 0` without a cast (930, 931); `Irreducible.ne_zero`,
    `Polynomial.map_monic_ne_zero` (978, 1041); `(completeGraph (Fin r)).Free ⊥` for variable
    `r ≥ 2` (1079); `¬IsAcyclic` from `chromaticNumber ≥ 3` (751); `1 < n` in `ℕ+` from `2 < n`
    (422); `0 ∉ s` for parts of a `Finpartition` (316, 538); `IsOfFinOrder (q : ZMod p)` for
    `0 < q < p` (985); `normSq ≥ 0` behind `levelSet.WellDefinedAt`; `Set.Finite.sub`.
15. **`omega` misses `1 < k + 1`** from `Fin` numerals inside a `Condition` (283); `norm_num; omega`
    works, so some instance path for `+` or `1` is not reducible.
16. **Lemma order:** a statement may need a lemma of its own file that is declared after it
    (107: `nonempty_cardSet`, so `erdos_107` uses a `sorry` instead).

## Borderline verdicts

- **Certified via sorried lemmas:** `erdos_138.variants.prime`, `.upper` and
  `erdos_107.ersz_bounds` are certified with lemmas of their files (`monoAP_guarantee_set_nonempty`,
  van der Waerden; `nonempty_cardSet`, Erdős–Szekeres) that are themselves stated with `sorry`.
- **268 (`junk, benign`)**: with `0 ∈ A` the junk terms `1/0 = 0` make the formal set the intended
  one plus translates; the statement only asks for nonempty interior, which the intended set
  already has, so it is weaker only in principle.
- **507 `lower`/`upper` (`junk, benign`)**: the `BddAbove` obligation is true but not proved (said
  in the comment).

## Sorries

72 certified statements use `-- sorry:` for side conditions that are evidently true but not
short: summability of series (`φ n / 2^n`, `1 / fib (2^k)`, Lambert-type series, `1 / (p log p)`
over primitive sets (164), irrationality-sequence series (258, 263, 264, 269, 270)), finiteness
(interval representations, components of polynomial sublevel sets, critical edge sets, supports of
cycle-length sums (65), Frobenius/Schur unrepresentable sets (434), circles through 3 points (506),
totient fibres (821)), existence (maximal Sidon sets, Dirichlet primes, `Nat.nth` of infinite sets,
Erdős–Szekeres (107), injective colourings (160), multicolour Ramsey (183), maximal triangle-free
supergraphs (619), greedy list colourings (753), Jacobsthal's bound (970), hypergraphs without
`k`-matchings (1020), `k!` in the set of 1063) and Neumann's lemma for coset covers (274). Each has
its reason next to it.
