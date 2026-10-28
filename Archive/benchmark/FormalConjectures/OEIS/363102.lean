/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Primality of continued fraction denominators $a(n)$ for $n \ge 3$

Auxiliary sequence A051403, defined as
$$\frac{(n+2) \sum_{k=0}^n k!}{2}$$

Denominator of the continued fraction $1/(2-3/(3-4/(4-5/(...(n-1)-n/(-2)))))$.
The sequence is defined by the formula:
$$a(n) = \frac{n^2 - 2}{\gcd(n^2 - 2, 2 \cdot A051403(n-3) + n \cdot A051403(n-4))}$$
The formula is valid for $n \ge 3$.

*References:*
- [A363102](https://oeis.org/A363102)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
- [A051403](https://oeis.org/A051403)
-/

/-! Mirrored from `FormalConjectures/OEIS/363102.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA363102


open Nat Finset

/--
Auxiliary sequence A051403, defined as
$$\frac{(n+2) \sum_{k=0}^n k!}{2}$$
-/
@[well_defined for body]
def a051403 (n : ℕ) : ℕ :=
  let fact_sum := Finset.sum (range (n + 1)) (fun k => k.factorial)
  ((n + 2) * fact_sum) / 2

/-- `0! + 1! + ⋯ + (m + 1)!` is even. -/
theorem two_dvd_sum_factorial : ∀ m, 2 ∣ ∑ k ∈ range (m + 2), k !
  | 0 => by decide
  | m + 1 => by
    rw [Finset.sum_range_succ]
    exact dvd_add (two_dvd_sum_factorial m) (Nat.dvd_factorial two_pos (by omega))

-- `(m + 2) ∑ k ≤ m, k!` is even (`two_dvd_sum_factorial`, or `m + 2 = 2`).
well_defined_iff (m : ℕ) : a051403 m if [] := by
  intro m
  wd_unfold
  simp only [iff_true]
  refine ⟨fun _ _ => trivial, ?_, two_ne_zero⟩
  rcases m with _ | m
  · decide
  · exact dvd_mul_of_dvd_right (two_dvd_sum_factorial m) _

/--
Denominator of the continued fraction $1/(2-3/(3-4/(4-5/(...(n-1)-n/(-2)))))$.
The sequence is defined by the formula:
$$a(n) = \frac{n^2 - 2}{\gcd(n^2 - 2, 2 \cdot A051403(n-3) + n \cdot A051403(n-4))}$$
The formula is valid for $n \ge 3$.
-/
@[well_defined for body]
def a (n : ℕ) : ℕ :=
  let num : ℕ := n ^ 2 - 2
  let a051403_nm3 := a051403 (n - 3)
  let a051403_nm4 := a051403 (n - 4)
  let denom_arg := 2 * a051403_nm3 + n * a051403_nm4
  -- The subtraction n^2 - 2 is safe for n >= 3.
  num / Nat.gcd num denom_arg

-- `n - 4` needs `n ≥ 4`; then `n ^ 2 - 2 > 0`, so the gcd is positive and divides it.
well_defined_iff (n : ℕ) : a n if 4 ≤ n := by
  intro n
  wd_unfold
  exact ⟨fun h => h.2.2.1, fun h => ⟨by nlinarith, by omega, h, Nat.gcd_dvd_left _ _,
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt (by nlinarith))).ne'⟩⟩


@[category test, AMS 11]
lemma a_3 : a 3 = 7 := by rfl

@[category test, AMS 11]
lemma a_4 : a 4 = 7 := by rfl

@[category test, AMS 11]
lemma a_5 : a 5 = 23 := by rfl

@[category test, AMS 11]
lemma a_6 : a 6 = 17 := by rfl

@[category test, AMS 11]
lemma a_7 : a 7 = 47 := by rfl


/--
Conjecture: The sequence contains only 1's and primes.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/363102.wip.lean#L283"]
theorem a_eq_one_or_prime : ∀ n : ℕ, 3 ≤ n → a n = 1 ∨ Nat.Prime (a n) := by
    sorry

-- junk, benign: at `n = 3` the formula reads `A051403(n - 4) = A051403(-1)`, truncated to
-- `A051403(0) = 1`; with the natural `A051403(-1) = 0` the gcd is `gcd(7, 2) = 1` as well, so
-- `a 3 = 7` either way (the true denominator, test `a_3`). For `n ≥ 4` everything is defined.
#well_defined_obligations a_eq_one_or_prime
prove_well_defined a_eq_one_or_prime

end OeisA363102
