# miniF2F: results

50 problems whose statement changed from v1 to v2s and that use partial operations (see
`README.md`). The two runs leave 8 problems failing in v1 and 12 in v2s, out of 50 each. Every
one of these failures was triaged by hand. Obligations that were true but missed by the
discharger were proved in the files (6 problems), so every failure listed below is a statement
that relies on a junk value, or one the checker cannot certify in principle.

## Summary

| Bucket | v1 | v2s |
|---|---|---|
| **Misformalization: junk makes the statement differ from the informal one** | 4 | 2 (+1 missed) |
| …of which the formal statement is false | 2 | 0 (+1 missed) |
| Benign junk (constrains only unused values, or a degenerate case) | 1 | 3 |
| Junk from guards v2s removed; self-refuting (no spurious solution) | 0 | 4 (+1 missed) |
| Self-guarding: the guard follows only from the hypothesis that uses it | 3 | 3 |
| Order: the guard is a later hypothesis | 1 | 1 |
| Discharger missed (proved by hand) | 4 | 6 |

"Missed" means a junk use that the checker does not see because `⁻¹` is untagged (see below).

Problems can fall into several buckets, so the columns do not add up to the failure count.

## Findings

**Misformalizations caught (true positives)**

- `induction_prod1p1onk3le3m1onn`, **v1 is false**. In `∏ k ∈ Icc 1 n, 1 + 1 / k ^ 3`, the
  binder's body is only `1`, and the `k` in `1 / k ^ 3` is an auto-bound `{k : ℝ}`. The
  checker flags it via the obligation `k ^ 3 ≠ 0`, and `k = 1/2` is a counterexample. v2s adds
  parentheses.
- `algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778`, **v1 is false**. For `r < 0`,
  `r ^ (1/3 : ℝ) = |r| ^ (1/3) / 2` in Mathlib, so it is not the cube root. Taking
  `r = -8u³` with `u = (3 + √5) / 2` satisfies `h₀`, but `r³ + r⁻³ < 0`. v2s excludes `r < 0`
  with `h₁ : r ^ (1/3) ≠ 1/2 * (-r) ^ (1/3)`. That hypothesis only works *because of* the junk
  value, so the checker still flags v2s, and `0 < r` would be the honest fix.
- `amc12a_2019_p12` v1 has no `0 < x, 0 < y`, so `Real.log` of negative numbers admits extra
  solutions, though they give the same answer. Fixed in v2s, which passes.
- `mathd_algebra_170` uses `5 + 6 / 10` in `ℤ`, which equals `5`, where `5.6` was meant. The
  answer happens to be the same, and **v2s did not fix it**.

**Junk that v2s introduced by removing guards (regressions)**

These include `aime_1990_p4`, `mathd_algebra_181`, `mathd_algebra_251` and `mathd_algebra_263`.
In each, v1 had explicit hypotheses such as `x ≠ 0` or `0 ≤ 19 + 3y`, and v2s dropped them,
apparently to match the informal text. The junk is self-refuting: a zero denominator or a
negative radicand cannot satisfy the hypothesis. In `mathd_algebra_270`, `∀ x, f x = 1 / (x + 2)`
now forces `f (-2) = 0`. In `mathd_algebra_293`, `x : ℝ` replaces `x : NNReal`, so for `x < 0`
both sides are `0`. None of these changes a truth value, but in every case v1 was the more careful
formalization.

**False positives the checker cannot avoid by design**

- Self-guarding: in `imo_1968_p5_1`, the hypothesis `f (x + a) = 1/2 + √(f x - f x²)` itself
  forces `1/2 ≤ f ≤ 1`, which is what the obligation needs. In `amc12a_2019_p9`, the
  recurrence's denominators are nonzero only by induction over the recurrence itself. In the
  `cubrt` problem, `h₀` refutes `r ^ (1/3) = 0`. Obligations of a hypothesis may only use
  *earlier* hypotheses, so none of these can be certified. All are benign.
- Order: in `aime_1999_p11`, the guard `m/n < 90` comes after the `tan` that uses it.

**Discharger misses (proved by hand)**

These are cast and `Finset.mem_Icc` facts, `Nat.gcd ∣ Nat.lcm`, and `ℕ`-subtraction bounds that
follow from `ℚ` equations. Each took a 1–3 line proof, and `grind` plus `positivity`/`norm_num`
closed none of them. The common patterns are conjunctive hypotheses with casts (`0 < m ∧ 0 < a ⊢
(a : ℝ) ≠ 0`) and membership in `Finset.Icc`.

## Coverage gap: `⁻¹` is untagged

No `a⁻¹` pattern exists, neither for `DivisionRing` nor for `ZMod`. Only `a / b` is tagged. Two
problems were missed because of this. With file-local tags `a⁻¹ if a ≠ 0` (`DivisionRing`) and
`a⁻¹ if IsUnit a` (`ZMod n`), checked in a scratch file, both are flagged:

- `mathd_algebra_129` v2s dropped v1's `a ≠ 0` before `a⁻¹`. This is self-refuting junk.
- `mathd_numbertheory_780`, **v2s is false**. `∃ x : ZMod m, x = 6⁻¹` is meant to say "6 is
  invertible mod m", but by junk it is always true. The `x` in `h₃` is also a fresh auto-bound
  `{x : ℕ}`, so `x = 36, m = 50` is a counterexample, which was checked in Lean. The `IsUnit 6`
  obligation catches the first problem. The second, auto-binding, is outside the scope of
  well-definedness. v1 states it correctly, with `6 * x % m = 1`.

Adding these two tags to the mirror is the obvious follow-up. The `ZMod` one belongs in
`Mathlib.Data.ZMod.Basic`, and the `DivisionRing` one near `Mathlib.Algebra.Field.Defs` or
wherever `#well_defined_home` puts it.

## Not detectable by well-definedness

Most v1→v2s changes in these 50 problems are about something else: answers made explicit,
multiple-choice handling, wrong constants, and hypotheses such as `∀ n, n ∣ Nat.sqrt 196` in
`mathd_numbertheory_35` v1. Those are outside the checker's scope, and none of them shows up as a
false negative here. Two statements are broken by auto-bound implicits; a separate
`autoImplicit false` check would catch both directly.

## Per problem (failing in at least one version)

| Problem | v1 | v2s | Bucket |
|---|---|---|---|
| aime_1990_p4 | ✓ | ✗ | v2s regression, self-refuting |
| aime_1999_p11 | ✗ | ✗ | order (guard after `tan`) |
| algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778 | ✗ | ✗ | **misformalization** (v1 false); v2s junk-dependent fix; + self-guarding |
| algebra_sum1onsqrt2to1onsqrt10000lt198 | ✓* | ✓* | discharger miss |
| amc12a_2019_p12 | ✗ | ✓ | **misformalization**, fixed |
| amc12a_2019_p9 | ✗ | ✗ | self-guarding (recurrence) |
| amc12b_2020_p5 | ✓ | ✓* | discharger miss (ℕ subtraction) |
| amc12b_2021_p4 | ✓* | ✓* | discharger miss |
| imo_1968_p5_1 | ✗ | ✗ | self-guarding |
| induction_prod1p1onk3le3m1onn | ✗ | ✓* | **misformalization** (v1 false), fixed |
| mathd_algebra_129 | ✓ | ✓ (missed) | `⁻¹` untagged; v2s regression |
| mathd_algebra_170 | ✗ | ✗ | **junk `6 / 10 : ℤ`**, not fixed |
| mathd_algebra_181 | ✓ | ✗ | v2s regression, self-refuting |
| mathd_algebra_251 | ✓ | ✗ | v2s regression, self-refuting |
| mathd_algebra_263 | ✓ | ✗ | v2s regression, self-refuting |
| mathd_algebra_270 | ✓ | ✗ | v2s regression, `f (-2) = 0` forced |
| mathd_algebra_293 | ✓ | ✗ | v2s regression, junk for `x < 0` |
| mathd_numbertheory_109 | ✗ | ✗ | junk `2 * 0 - 1`, benign |
| mathd_numbertheory_530 | ✓* | ✓* | discharger miss |
| mathd_numbertheory_780 | ✓ | ✓ (missed) | `ZMod` `⁻¹` untagged; **v2s false** |

✓* means it passes after a manual proof in `prove_well_defined … by`.
