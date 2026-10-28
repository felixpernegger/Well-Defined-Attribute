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
# Determinants of 2 X 2 matrices of non-overlapping blocks of 4 consecutive primes

$a(n) = p_{4n-3}p_{4n} - p_{4n-2}p_{4n-1}$ where $p_k$ is the k-th prime number (1-indexed).

*References:*
- [A117027](https://oeis.org/A117027)
-/

/-! Mirrored from `FormalConjectures/OEIS/117027.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA117027

open Nat Int Filter

/-- a n is the determinant of a 2x2 matrix of non-overlapping blocks of 4 consecutive primes. -/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℤ :=
  if 0 < n then
    let k := 4 * n
    let pPrime (i : ℕ) : ℤ := (Nat.nth Nat.Prime i : ℤ)

    let p₁ := pPrime (k - 4) -- p_{4n-4} in 0-indexed Mathlib
    let p₂ := pPrime (k - 1) -- p_{4n-1} in 0-indexed Mathlib
    let p₃ := pPrime (k - 3) -- p_{4n-3} in 0-indexed Mathlib
    let p₄ := pPrime (k - 2) -- p_{4n-2} in 0-indexed Mathlib

    p₁ * p₂ - p₃ * p₄
  else
    0

-- There are infinitely many primes, and `4 n ≥ 4` for `n > 0`.
well_defined_iff (n : ℕ) : a n if [] := by
  intro n
  wd_unfold
  simp only [iff_true, Set.Infinite.encard_eq Nat.infinite_setOfPred_prime, ENat.natCast_lt_top,
    implies_true, true_and, and_true]
  split_ands <;> intro h <;> omega

@[category API, AMS 11]
lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have h1 : (13).Prime := by decide
  exact Nat.nth_count h1

@[category API, AMS 11]
lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have h1 : (17).Prime := by decide
  exact Nat.nth_count h1

@[category API, AMS 11]
lemma nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  have h1 : (19).Prime := by decide
  exact Nat.nth_count h1

@[category API, AMS 11]
lemma nth_prime_eight : Nat.nth Nat.Prime 8 = 23 := by
  have h1 : (23).Prime := by decide
  exact Nat.nth_count h1

@[category API, AMS 11]
lemma nth_prime_nine : Nat.nth Nat.Prime 9 = 29 := by
  have h1 : (29).Prime := by decide
  exact Nat.nth_count h1

@[category API, AMS 11]
lemma nth_prime_ten : Nat.nth Nat.Prime 10 = 31 := by
  have h1 : (31).Prime := by decide
  exact Nat.nth_count h1

@[category API, AMS 11]
lemma nth_prime_eleven : Nat.nth Nat.Prime 11 = 37 := by
  have h1 : (37).Prime := by decide
  exact Nat.nth_count h1

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  rfl

@[category test, AMS 11]
theorem a_1 : a 1 = -1 := by
  dsimp [a]
  rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven]
  norm_num

@[category test, AMS 11]
theorem a_2 : a 2 = -12 := by
  dsimp [a]
  rw [Nat.nth_prime_four_eq_eleven, nth_prime_seven, nth_prime_five, nth_prime_six]
  norm_num

@[category test, AMS 11]
theorem a_3 : a 3 = -48 := by
  dsimp [a]
  rw [nth_prime_eight, nth_prime_eleven, nth_prime_nine, nth_prime_ten]
  norm_num

/-- The count of positive terms among $a(1)$, ..., $a(N)$. -/
@[well_defined for body]
noncomputable def positiveCount (N : ℕ) : ℕ :=
  (List.range N).countP (fun n => 0 < a (n + 1))

/-- The count of negative terms among $a(1)$, ..., $a(N)$. -/
@[well_defined for body]
noncomputable def negativeCount (N : ℕ) : ℕ :=
  (List.range N).countP (fun n => a (n + 1) < 0)

/-- The sequence of ratios $P(N)/Neg(N)$ as a sequence of real numbers. -/
@[well_defined for body]
noncomputable def ratioSeq (N : ℕ) : ℝ :=
  if negativeCount N = 0 then
    0
  else
    (positiveCount N : ℝ) / (negativeCount N : ℝ)

-- The division is guarded by `negativeCount N ≠ 0`.
well_defined_iff (N : ℕ) : ratioSeq N if [] := by
  intro N
  wd_unfold
  simp only [iff_true]
  exact fun h => Nat.cast_ne_zero.2 h

/--
This suggests the ratio is approaching a limit close to 0.87.

Formalized as: The sequence of ratios $P(N)/Neg(N)$ converges to a limit L,
and L is in the interval (0.8, 0.9).
-/
@[category research open, AMS 11]
theorem conjecture :
  ∃ L : ℝ, Tendsto ratioSeq atTop (nhds L) ∧ 0.8 < L ∧ L < 0.9 :=
-- tool: the generator put the check between `:=` and the proof `by sorry` (column 0).
by sorry

#well_defined_obligations conjecture
prove_well_defined conjecture

end OeisA117027
