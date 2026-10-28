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
# Chua's Euclidean prime sequence

For a product $n$ of the preceding terms, Chua's sequence chooses the least
prime dividing $d + n / d$ for some divisor $d$ of $n$. The open question is
whether every prime occurs.

*References:*
- [OEIS A167604](https://oeis.org/A167604)
- Andrew R. Booker,
  [A variant of the Euclid--Mullin sequence containing every prime](https://arxiv.org/abs/1605.08929)
-/

/-! Mirrored from `FormalConjectures/OEIS/167604.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA167604

/-- The least prime occurring among the sums $d + n / d$ for divisors $d$ of $n$.

Taking the least prime factor of the product gives the same minimum and makes the definition
directly executable. -/
@[well_defined for body]
def next (n : ℕ) : ℕ :=
  Nat.minFac (∏ d ∈ n.divisors, (d + n / d))

-- `n.divisors` asks for `n ≠ 0`; then the product has the factor `1 + n ≥ 2`, so it is `≠ 1`.
well_defined_iff (n : ℕ) : next n if n ≠ 0 := by
  intro n
  wd_unfold
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun _ => h,
      fun x hx => ⟨Nat.dvd_of_mem_divisors hx, (Nat.pos_of_mem_divisors hx).ne'⟩, fun h3 => ?_⟩
    have h1 : (1 + n / 1) ∣ ∏ d ∈ n.divisors, (d + n / d) :=
      Finset.dvd_prod_of_mem _ (Nat.one_mem_divisors.mpr h)
    rw [h3, Nat.dvd_one, Nat.div_one] at h1
    omega

/-- Product of the first $n$ terms of Chua's sequence. -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
@[well_defined]
def product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)

/-- Every partial product is positive (`minFac` is positive). -/
theorem product_ne_zero (n : ℕ) : product n ≠ 0 := by
  induction n with
  | zero => simp [product]
  | succ k ih => simp only [product]; exact Nat.mul_ne_zero ih (Nat.minFac_pos _).ne'

#well_defined_obligations product
prove_well_defined product by
  exact product_ne_zero _

/-- Chua's sequence, extended by $a(0) = 1$. -/
@[well_defined for body]
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)

well_defined_iff (n : ℕ) : a n if [] := by
  intro m
  wd_unfold
  simp only [iff_true]
  intro n _
  exact product_ne_zero n

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  norm_num [a, product, next]

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  norm_num [a, product, next]

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by
  norm_num [a, product, next,
    show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]

@[category test, AMS 11]
theorem a_4 : a 4 = 11 := by
  norm_num [a, product, next,
    show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
    show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]

/-- Does Chua's sequence contain every prime? -/
@[category research open, AMS 11]
theorem conjecture :
    answer(sorry) ↔ ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  sorry

#well_defined_obligations conjecture
prove_well_defined conjecture

end OeisA167604
