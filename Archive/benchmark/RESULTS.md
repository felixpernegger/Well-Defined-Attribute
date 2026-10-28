# miniF2F: results

All 488 problems, each in v1 and in v2s (see `README.md`). After triage, **39 statements fail in v1
and 59 in v2s**. Every failure has a comment in its section saying why. Obligations that were true
but missed by the discharger were proved by hand: 38 problems in v1 and 50 in v2s use
`prove_well_defined … by`. Hard but evidently true obligations were `sorry`'d (see below). No
obligation is left **UNRESOLVED**: each one was proved, sorried, or shown to be false as stated.

## Summary

| Bucket (comment prefix) | v1 | v2s |
|---|---|---|
| **`JUNK` / `MISFORMALIZATION`**: the junk changes what the statement says | 14 | 13 |
| …of which the statement is false or vacuous | 10 | 8 |
| `junk, regression`: guards v1 had, dropped by v2s; self-refuting or benign | – | 16 |
| `junk, benign`: junk only in unused values or degenerate cases | 10 | 9 |
| `self-guarding`: the guard follows only from the hypothesis that uses it | 14 | 18 |
| `order`: the guard is a later hypothesis | 1 | 1 |
| `intended truncation`: `ℕ` `/`, `%` meant as quotient and remainder | 0 | 2 |
| **failing in total** | **39** | **59** |

Two v2s problems (`mathd_algebra_437`, `imo_1966_p4`) are both junk and regressions; the table
counts them under `JUNK`.

## Misformalizations found via junk values

| Problem | v1 | v2s | What |
|---|---|---|---|
| `aime_1984_p5` | **false**† | junk-dependent fix | `logb b x = log \|x\| / log b`: `a = -64`, `b = 8` give `a * b = -512` |
| `aime_1988_p3` | **false**† | fixed | at `x = 1` both sides of `h₁` are `logb _ 0 = 0`, and `0 ≠ 27` |
| `amc12a_2020_p10` | **false**† | fixed | at `n = 1` both sides of `h₁` are `logb _ 0 = 0`; digit sum `1 ≠ 13` |
| `induction_prod1p1onk3le3m1onn` | **false** | fixed | `∏ k ∈ s, 1 + 1/k^3` parses as `(∏ 1) + 1/k^3`, with an auto-bound `{k : ℝ}` |
| `imo_1967_p3` | **false**† | **false**† | same precedence bug: `(∏ c (m+i)) - c k`; counterexample `n=2, k=1, m=3` |
| `amc12a_2020_p13` | **false**† | **false** | `n ^ (1 / c)`: the `ℕ` exponent `1 / c` is `0`, so `h₂` is `1 = 1` |
| `mathd_algebra_282` | **false** | **false** | `8 ^ (1 / 3) = 8 ^ 0 = 1`, not `2`; the sum becomes 78 |
| `algebra_cubrtrp1oncubrtreq3_…` | **false** | junk-dependent fix | `r ^ (1/3 : ℝ)` for `r < 0` is not the cube root |
| `mathd_algebra_275` | **vacuous**† | **vacuous** | `11 ^ (1 / 4) = 1`, so the hypothesis reads `1 = 1/5` |
| `amc12a_2003_p25` | **vacuous**† | broken | the domain is encoded as `{x \| 0 ≤ √…}`, which is everything |
| `mathd_algebra_314` | **trivial** | fixed | in `ℕ`, `1 / 4 = 0` |
| `amc12a_2019_p12` | junk | fixed | `log` of possibly negative `x, y`; same answer |
| `mathd_algebra_170` | junk | junk | `6 / 10 : ℤ = 0`, so the bound is 5, not 5.6; same answer |
| `imo_1982_p1` | junk | junk | truncated `f (m+n) - f m - f n` weakens `h₀`; whether it stays true is unclear |
| `imo_1959_p1` | ok | **false**† | `Irreducible ((21n+4)/(14n+3))` in `ℕ`, where the quotient is `1` |
| `mathd_algebra_437` | ok | **false**† | `45 ^ (1/3) = 1` in `ℤ`, so `n = -1` |
| `mathd_numbertheory_780` | ok | **false**† | `∃ x, x = 6⁻¹` is true by junk; the `x` in `h₃` is auto-bound (counterexample `x=36, m=50`) |
| `imo_1966_p4` | ok | junk | `h₀` only excludes `k ≤ n`, allowing `cos (2^n x) = 0`; harmless only by coincidence |
| `mathd_algebra_184` | ok | **vacuous**† | `n + 1` wraps around in `Fin 3`, so `h₄` forces the ratio `r = 1`, which it excludes |

† checked in Lean. For a false statement, the sorried statement was instantiated at the
counterexample and `False` derived. For a vacuous one, `False` was derived from the hypotheses.
The other claims follow by hand from Mathlib's junk values. For `mathd_algebra_282`, "false" assumes
the intended answer 79 is right.

All 19 were flagged through their junk values. Of these, v2s fixes 7 (two only through junk),
makes 5 worse (3 newly false, 1 newly vacuous, 1 new junk), and leaves 7 broken. The most common root cause is `ℕ`
division in exponents (`x ^ (1 / 3)`).

## Other observations

- **v2s regressions.** In 16 more problems, v2s drops guards that v1 had (`x ≠ 0`, `0 < x`,
  `x : NNReal` changed to `x : ℝ`, `ℤ` changed to `ℕ`). None changes a truth value: the junk
  instance is either self-refuting or only constrains unused values.
- **Not junk, found while triaging.**
  - v2s `amc12_2000_p6` constrains `p` twice and `q` never, and its `¬∃ … ∧ ¬∃ …` chain nests.
  - v2s `mathd_algebra_142` defines a line `L` but never puts `B, C` on it.
  - v2s `mathd_algebra_156` has contradictory hypotheses.
  - v2s `mathd_numbertheory_254` is meaningless.
  - v1 `mathd_numbertheory_35` assumes `∀ n, n ∣ 14`.
- **Dataset problems.** v2s `mathd_numbertheory_198` does not parse, because the `:` is missing.
  v2s also swaps every `split` label relative to v1 and openai/miniF2F.

## Findings about the checker

1. **Self-guarding is the main source of false alarms** (14 + 18 failures). Examples are
   `√(f x - f x²)` inside `h₁`, recurrences `a (n+2) = … / (2 a n - a (n+1))`, and
   `(n+5)/(n-3) = 2`. A hypothesis's obligations may only use *earlier* hypotheses, so these can
   never pass. Allowing the obligations of a hypothesis `h : P` to assume `P` itself (`P → wd`)
   would accept exactly the cases where the junk instance is self-refuting. Every self-guarding
   and self-refuting case above would then pass, while the genuine junk would still be flagged:
   `170`, `270`, `282` and the like still fail under `P`.
2. **`⁻¹` had no tag.** It is now tagged in the mirror: `a⁻¹ if a ≠ 0` for `DivisionRing`
   (`Mathlib.Algebra.Field.Defs`) and `a⁻¹ if IsUnit a` for `ZMod n` (`Mathlib.Data.ZMod.Basic`).
   They caught `mathd_numbertheory_780` and `mathd_algebra_129`, and produced 7 true `ZMod`
   obligations. The results are unchanged from the earlier run with file-local tags.
3. **Runtime exceptions escaped the discharger** (fixed). `discharge` (`Statement.lean`) used
   `try … catch _`, which does not catch runtime exceptions. In `amc12a_2003_p1` and
   `imo_1981_p6`, `maximum recursion depth` from inside `wd_discharger` aborted
   `#well_defined_obligations` and `prove_well_defined`. It now counts as a failed attempt
   (`tryCatchRuntimeEx`; regression test in `Statement/Regressions.lean`). Both problems now run with
   auto-discharge on and show the obligation as `✗`.
4. **`grind` misses hypothesis-aware arithmetic.** Typical misses were casts with `∧`-hypotheses
   (`0 < m ∧ 0 < a ⊢ (a : ℝ) ≠ 0`), `Finset.Icc` membership, `x ^ 2 ≠ 0` from `0 < x`, and
   `Real.log x ≠ 0` from `1 < x`. The benchmark's discharger extension (`casesm`, `omega`,
   `norm_cast`, `nlinarith`, `Real.log_pos`) closes most of them. The remaining misses
   (`Nat.le_self_pow`, `ZMod` units, factorial divisibility, `rpow` positivity, …) were proved by
   hand.
5. **Tags of core** (`Archive/WellDefinedOldMathlib/Init/`, added after the first full run). Re-running
   with them changed three problems. v2s `mathd_algebra_184` became a finding: `Fin 3`
   wrap-around (`Fin.add`, a questionable tag in `Archive/Questionable/Core.md`) makes it vacuous. v1
   `numbertheory_prmdvsneqnsqmodpeq0` (`n ^ 2 % p` on `ℤ` needs `↑p ≠ 0`) and v2s
   `mathd_numbertheory_198` (`(digits 10 (5 ^ 2005))[1]!` needs `1 < length`) got short proofs.
   `%` on `ℕ` produced no new failure.
6. **The checker sees through instances.** `‖z‖` on `ℂ` produced a `0 ≤ normSq z` obligation
   from the `√` inside the norm. It is correct but surprising.
7. **Tags of Mathlib** (the ~460 reviewed mirror modules of `Archive/Priority.md`, added after
   finding 5). Re-running with them changed 19 statements (7 in v1, 12 in v2s):
   - Three v1 statements turned out **false**, all through the new `Real.logb` tag
     (`0 < b, b ≠ 1, 0 < x`): `aime_1984_p5`, `aime_1988_p3` and `amc12a_2020_p10`. v2s fixes all
     three (`aime_1984_p5` only up to a benign `log 0`), which independently confirms the tag.
   - Four are new benign or self-guarding failures: `amc12a_2010_p11` in v1 and v2s (`logb 1`),
     and in v2s `aime_1984_p5` (`log 0`) and `mathd_numbertheory_48` (`digits 1`).
   - Ten are true obligations that the discharger missed, now proved by hand: `logb`
     positivity (`Real.logb_pos`), `ℕ+` subtraction under `Even`/`Odd`, `Function.invFun` (a
     preimage exists), and `∀ k ∈ Finset.Icc …, _ ∧ _ ∧ _` from `logb` inside sums. The old hand
     proof of `amc12a_2019_p21` (v1 and v2s) needed the new `zpow` condition `z = 0 → 0 ≤ k ^ 2`.

   No other problem changed.

## Sorries

| Problem | Version | Obligation (evidently true) |
|---|---|---|
| `imo_1966_p4` | v1, v2s | `sin`, `cos` of `2^k x` nonzero, given `h₀` (needs `cos y = 0 ↔ y = (2m+1)π/2`) |
| `imo_1981_p6` | v2s | the tower `(2 ^ ·)^[1984] 1 ≥ 3` |
| `mathd_numbertheory_543` | v1, v2s | `30 ^ 4` has at least 2 divisors (proofs make Lean evaluate `divisors 810000`) |

## Pilot

The first round looked at 50 problems, all of which v2s changes, all using partial operations
(`MiniF2F/selection.txt`). It found the first four misformalizations above and the `⁻¹` gap. Its
sections were carried over unchanged into the full files.

## Per problem (failing or sorried in at least one version)

`✗` failing, `s` passes with a `sorry`, `✓` passes.

| Problem | v1 | v2s | Triage (v1 / v2s) |
|---|---|---|---|
| aimeII_2020_p6 | ✗ | ✗ | self-guarding |
| aime_1983_p1 | ✗ | ✓ | junk, benign, fixed in v2s / – |
| aime_1983_p3 | ✗ | ✗ | junk, benign |
| aime_1983_p9 | ✓ | ✗ | – / junk, benign |
| aime_1984_p5 | ✗ | ✗ | JUNK, statement false, fixed in v2s / junk, benign (`log 0`) |
| aime_1988_p3 | ✗ | ✓ | JUNK, statement false, fixed in v2s / – |
| aime_1990_p4 | ✓ | ✗ | – / junk, regression (v1 had `h₁`–`h₃`) |
| aime_1991_p9 | ✗ | ✗ | self-guarding |
| aime_1999_p11 | ✗ | ✗ | order |
| algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778 | ✗ | ✗ | JUNK, statement false / JUNK |
| algebra_ineq_nto1onlt2m1on | ✗ | ✓ | junk, benign, fixed in v2s / – |
| algebra_others_exirrpowirrrat | ✗ | ✗ | junk, benign |
| amc12a_2003_p25 | ✗ | ✗ | JUNK, statement vacuous / JUNK |
| amc12a_2009_p25 | ✗ | ✗ | self-guarding |
| amc12a_2010_p11 | ✗ | ✗ | self-guarding (`logb 1 _ = 0`) |
| amc12a_2019_p12 | ✗ | ✓ | JUNK, fixed in v2s / – |
| amc12a_2019_p9 | ✗ | ✗ | self-guarding |
| amc12a_2020_p10 | ✗ | ✓ | JUNK, statement false, fixed in v2s / – |
| amc12a_2020_p13 | ✗ | ✗ | JUNK, statement false |
| amc12a_2020_p9 | ✗ | ✗ | junk, benign |
| amc12b_2002_p11 | ✗ | ✗ | self-guarding (first obligation) |
| amc12b_2003_p17 | ✓ | ✗ | – / junk, regression (v1 had `0 < x ∧ 0 < y`) |
| amc12b_2021_p3 | ✗ | ✗ | self-guarding |
| imo_1959_p1 | ✓ | ✗ | – / JUNK, statement false |
| imo_1966_p4 | s | ✗ | – / JUNK, regression (v1 excluded all `k`) |
| imo_1967_p3 | ✗ | ✗ | MISFORMALIZATION, statement false |
| imo_1968_p5_1 | ✗ | ✗ | self-guarding |
| imo_1977_p5 | ✓ | ✗ | – / intended truncation |
| imo_1981_p6 | ✓ | s | sorry: the tower `(2 ^ ·)^[1984] 1` is huge, in particular `≥ 3` |
| imo_1982_p1 | ✗ | ✗ | JUNK |
| imo_1985_p6 | ✗ | ✓ | junk, benign, fixed in v2s / – |
| imo_2001_p6 | ✗ | ✗ | self-guarding |
| induction_prod1p1onk3le3m1onn | ✗ | ✓ | MISFORMALIZATION, fixed in v2s / – |
| mathd_algebra_11 | ✓ | ✗ | – / junk, regression (v1 had `a ≠ 2 * b`); self-refuting (`0 ≠ 5`). |
| mathd_algebra_125 | ✓ | ✗ | – / junk, regression (v1 used `ℤ`) |
| mathd_algebra_129 | ✓ | ✗ | – / junk, regression (v1 had `a ≠ 0`); self-refuting (`1/2 - 0⁻¹ ≠ 1`). Missed in the pilot, when `⁻¹` was untagged. |
| mathd_algebra_139 | ✗ | ✗ | junk, benign / junk, regression (v1 had `x ≠ 0`, `y ≠ 0`) |
| mathd_algebra_156 | ✓ | ✗ | – / self-guarding |
| mathd_algebra_17 | ✗ | ✗ | self-guarding |
| mathd_algebra_170 | ✗ | ✗ | JUNK, not fixed in v2s |
| mathd_algebra_181 | ✓ | ✗ | – / junk, regression (v1 had `n ≠ 3`); self-refuting (`8 / 0 = 0 ≠ 2`). |
| mathd_algebra_184 | ✓ | ✗ | – / JUNK, statement vacuous (`Fin 3` wrap-around in `h₄`) |
| mathd_algebra_245 | ✓ | ✗ | – / junk, regression (v1 had `x ≠ 0`) |
| mathd_algebra_251 | ✓ | ✗ | – / junk, regression (v1 had `x ≠ 0`); self-refuting (`3 + 0 ≠ 0`). |
| mathd_algebra_263 | ✓ | ✗ | – / junk, regression (v1 had `0 ≤ 19 + 3 * y`); self-refuting (`√ = 0 ≠ 7`). |
| mathd_algebra_267 | ✓ | ✗ | – / junk, regression (v1 had `x ≠ 1`, `x ≠ -2`); self-refuting. |
| mathd_algebra_270 | ✓ | ✗ | – / junk, regression (v1 excluded `x = -2`) |
| mathd_algebra_275 | ✗ | ✗ | JUNK, statement vacuous |
| mathd_algebra_282 | ✗ | ✗ | JUNK, statement false |
| mathd_algebra_293 | ✓ | ✗ | – / junk, regression (v1 had `x  |
| mathd_algebra_31 | ✓ | ✗ | – / self-guarding |
| mathd_algebra_314 | ✗ | ✓ | JUNK, statement trivial, fixed in v2s / – |
| mathd_algebra_332 | ✗ | ✗ | self-guarding |
| mathd_algebra_35 | ✓ | ✗ | – / junk, regression (v1 had `x ≠ 0`) |
| mathd_algebra_433 | ✗ | ✗ | junk, benign |
| mathd_algebra_437 | ✓ | ✗ | – / JUNK, statement false, regression |
| mathd_algebra_493 | ✗ | ✗ | junk, benign |
| mathd_algebra_59 | ✓ | ✗ | – / junk, benign |
| mathd_algebra_69 | ✗ | ✗ | self-guarding |
| mathd_algebra_80 | ✓ | ✗ | – / junk, regression (v1 had `x ≠ -1`); self-refuting (`0 ≠ 2`). |
| mathd_numbertheory_109 | ✗ | ✗ | junk, benign |
| mathd_numbertheory_136 | ✓ | ✗ | – / intended truncation (`/`, `%` as quotient and remainder); `n = 0` is self-refuting. |
| mathd_numbertheory_221 | ✓ | ✗ | – / junk, regression (v1 had `0 < x`); benign (`divisors 0 = ∅`). |
| mathd_numbertheory_254 | ✓ | ✗ | – / self-guarding |
| mathd_numbertheory_451 | ✗ | ✗ | self-guarding |
| mathd_numbertheory_48 | ✓ | ✗ | – / self-guarding (`digits 1`) |
| mathd_numbertheory_521 | ✗ | ✗ | self-guarding |
| mathd_numbertheory_543 | s | s | sorry: `1` and `30 ^ 4` are distinct divisors of `30 ^ 4` (proofs here make Lean evaluate |
| mathd_numbertheory_780 | ✓ | ✗ | – / JUNK, statement false |
