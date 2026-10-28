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
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/110475.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!
# Number of symbols '*' and '^' to write the canonical prime factorization of n

The canonical prime factorization is $n = p_1^{e_1} p_2^{e_2} \cdots p_k^{e_k}$.
The written form is $p_1^{\wedge} e_1 * p_2^{\wedge} e_2 * \cdots * p_k^{\wedge} e_k$,
where the $\wedge$ appears only if $e_i > 1$.
$a(n) = (\text{number of distinct prime factors}) - 1 +$
$(\text{number of distinct prime factors with exponent } > 1)$.

*References:*
- [A110475](https://oeis.org/A110475)
-/

/-! Mirrored from `FormalConjectures/OEIS/110475.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA110475

/--
The primary defining sequence `a`.
$a(n)$ is the number of symbols '*' and '^' to write the canonical prime factorization of $n$.
-/
-- `n.factorization` asks for `n ≠ 0`, and `numDistinctPrimes - 1` for a prime factor (`n ≥ 2`);
-- at `n = 1` the truncation `0 - 1 = 0` coincides with the intended `a 1 = 0`.
@[well_defined if [(2 : ℕ) ≤ n]
  by all_goals try first
    | wd_conds
    | (rw [Nat.support_factorization, Finset.one_le_card, Nat.nonempty_primeFactors]; omega)]
noncomputable def a (n : ℕ) : ℕ :=
  let f := Nat.factorization n
  let s := f.support
  let numDistinctPrimes := s.card
  let numAsterisks := numDistinctPrimes - 1
  let numCarets := (s.filter fun p => f p > 1).card
  numAsterisks + numCarets

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by
  dsimp [a]
  simp

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by
  dsimp [a]
  have h2 : Nat.Prime 2 := by decide
  rw [Nat.Prime.factorization h2]
  simp

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by
  dsimp [a]
  have h3 : Nat.Prime 3 := by decide
  rw [Nat.Prime.factorization h3]
  simp

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by
  dsimp [a]
  have : (4 : ℕ) = 2 ^ 2 := by rfl
  rw [this, Nat.Prime.factorization_pow (by decide)]
  simp [Finset.filter_singleton]

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by
  dsimp [a]
  have h5 : Nat.Prime 5 := by decide
  rw [Nat.Prime.factorization h5]
  simp

/-- The set of exceptional integers. -/
@[well_defined]
def exceptionalSet : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 9, 11}

/--
It is conjectured that $1,2,3,4,5,6,7,9,11$ are the only positive integers
which cannot be represented as the sum of two elements of indices $n$ such that $a(n) = 1$.
-/
@[category research open, AMS 11]
theorem conjecture :
  ∀ m > 0, m ∉ exceptionalSet ↔ ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y := by
  sorry

-- junk, self-refuting: `x` and `y` range over all of `ℕ`; at `x = 0` the junk `a 0 = 0`
-- (`factorization 0 = 0`) falsifies `a x = 1`, so `0` is excluded as a summand, as intended (there
-- is no `a(0)`); at `x = 1` the truncation gives the intended `a 1 = 0`.
#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA110475
