# Erdős problems (formal-conjectures): results

The 702 files of `FormalConjectures/ErdosProblems` (formal-conjectures commit `12eb5ac3`), one
benchmark file each, checked with `prove_well_defined` against the tags of `WellDefinedMathlib`
(Mathlib, core, the vendored `FormalConjecturesForMathlib`). The main statements are the
declarations tagged `category research …` or `textbook`, 1889 of them, plus 9 recursive local
definitions certified on their own: 1898 checks. See `old/benchmark/README.md` for the setup;
`status.tsv` is the last run (per file), `triage.tsv` lists every unsolved obligation.

**820 of the 1898 checks succeed** (39 of them with a `sorry` for an evidently true side
condition), **1078 fail**. As agreed, the triage is prioritized: every failure that is not
asymptotic and has an obligation without hypotheses in context (priority 1, 46 files) is triaged
completely, plus a random 10% sample of the other non-asymptotic failures (40 theorems). 80 failing
statements carry a triage comment; **998 are untriaged** (647 asymptotic, 351 not).

**No triaged statement is false or vacuous because of junk.** Three statement groups are weaker
than intended or true only by junk:

| Problem | What | |
|---|---|---|
| `lambert_series_eq_num_divisor_sum` (1049) | `∑' 1/(t^n - 1) = ∑' d(n)/t^n` for every `t : ℚ`; the Lambert series identity needs `|t| > 1` (the problem has `t > 1`). For `|t| ≤ 1` it still holds, only by junk: both series diverge (`tsum = 0`), or the terms are `1/0 = 0`. A hypothesis is missing. | missing hypothesis |
| `erdos_195.variants.leq_5_bound`, `leq_4_bound` | `5 ≥ sSup S`: `sSup S = 0` for an unbounded `S ⊆ ℕ`, so the statement does not imply that `S` is bounded, which the informal bound says. (`S` is bounded, so it is true either way.) | weaker than intended† |
| `erdos_503` and 4 variants | maxima of `A.ncard` over isosceles sets: an infinite isosceles set would count as `0`, so the statements do not rule them out. (They do not exist.) | weaker than intended† |

† the junk fact used (`sSup` of an unbounded `S ⊆ ℕ` is `0`; `ncard` of an infinite set is `0`)
checked in Lean.

## Summary

| Outcome | Statements |
|---|---|
| certified by `wd_discharger` alone (`wd_unfold`, `grind`) | 612 |
| certified with the named tactics of `old/WellDefinedBenchmark.lean` (`wd_lt_tactics`, `wd_erdos`, `wd_arith`, `wd_free_bot`) | 158 |
| certified with a hand proof | 11 |
| certified with a `sorry` (evidently true side condition, reason in the file) | 39 |
| **certified in total** | **820** |
| `junk, benign`: junk only at degenerate values or coinciding with the intended value | 59 |
| `JUNK, weaker than intended` / `missing hypothesis` (table above) | 8 |
| `self-guarding` (incl. one in the conclusion) | 5 |
| `junk, self-refuting`: the junk value falsifies the hypothesis containing it | 3 |
| `intended truncation`: `ℕ` division meant as floor | 3 |
| `junk, benign (overtagging)`, `junk, degenerate` | 2 |
| untriaged, asymptotic statement (`atTop`, `Tendsto`, `=O`, `≪`, `limsup`, `∀ᶠ`, density) | 647 |
| untriaged, other | 351 |
| **failing in total** | **1078** |

The sample of the other non-asymptotic failures (40 theorems) found 19 statements whose
obligations are true but missed by the discharger (13 now proved, 6 with a `sorry`), 11 benign
junk instances, 4 intended truncations, 2 self-guarding and 2 self-refuting ones, one overtagging
and one degenerate case, and no misformalization. Asymptotic statements were neither triaged nor
sampled. "Asymptotic" is a syntactic label (`benchmark.py buckets`): the statement's text contains
`atTop`, `Tendsto`, `=O`, `≪`, `limsup`, `∀ᶠ` or "density"; it is not checked that the failing
obligations lie inside the limit. Of the 647, only 135 fail solely on obligations of the shape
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
   (`old/Questionable/Overtagging.md`).
4. **Overtagging left:** `⨆`/`sSup` on `ℕ` still require `Nonempty` (`⨆ ∅ = 0 = ⊥` is
   meaningful, 647, 1084); `girth` requires `¬IsAcyclic` (`⊤` for forests is the convention, 108).
5. **Named tactics** (`old/WellDefinedBenchmark.lean`, called explicitly in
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

## Sorries

39 certified statements use `-- sorry:` for side conditions that are evidently true but not
short: summability of series (`φ n / 2^n`, `1 / fib (2^k)`, Lambert-type series), finiteness
(interval representations, components of polynomial sublevel sets, critical edge sets), existence
(maximal Sidon sets, Dirichlet primes, `Nat.nth` of infinite sets) and Neumann's lemma for coset
covers (274). Each has its reason next to it.
