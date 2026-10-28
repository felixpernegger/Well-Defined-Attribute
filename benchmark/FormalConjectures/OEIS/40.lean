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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/40.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# The prime numbers

The $n$-th prime number $p_n$, where $p_1 = 2$.

*References:*
- [A000040](https://oeis.org/A000040)
-/

/-! Mirrored from `FormalConjectures/OEIS/40.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA40

/-- The sequence of prime numbers, with $a(0) = 0$ and $a(n) = p_n$ for $n \ge 1$. -/
@[well_defined by
  all_goals rw [Set.Infinite.encard_eq Nat.infinite_setOfPred_prime]; exact ENat.natCast_lt_top _]
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 => Nat.nth Nat.Prime n'

-- `Nat.nth Nat.Prime` is defined everywhere: there are infinitely many primes.

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  change Nat.nth Nat.Prime 0 = 2
  exact Nat.nth_prime_zero_eq_two

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  change Nat.nth Nat.Prime 1 = 3
  exact Nat.nth_prime_one_eq_three

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by
  change Nat.nth Nat.Prime 2 = 5
  exact Nat.nth_prime_two_eq_five

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 7 := by
  change Nat.nth Nat.Prime 3 = 7
  exact Nat.nth_prime_three_eq_seven

/--
**Conjecture from Thomas Ordowski (2023)**:
$\log \log a(n+1) - \log \log a(n) < 1/n$ for $n > 0$.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 0 < n) :
    Real.log (Real.log (a (n + 1) : ℝ)) - Real.log (Real.log (a n : ℝ)) < 1 / (n : ℝ) := by
  sorry

#well_defined_obligations conjecture
-- `a n` is prime for `n > 0`.
attribute [well_defined by
  all_goals have key : ∀ m, 0 < m → 0 < (a m : ℝ) ∧ 0 < Real.log (a m) := fun m hm => (by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have hp := Nat.prime_nth_prime k
    simp only [zero_add, a]
    exact ⟨by exact_mod_cast hp.pos, Real.log_pos (by exact_mod_cast hp.one_lt)⟩)
  all_goals first
    | exact Nat.cast_ne_zero.2 hn.ne'
    | exact (key _ hn).1
    | exact (key _ hn).2
    | exact (key _ n.succ_pos).1
    | exact (key _ n.succ_pos).2
  ] conjecture

end OeisA40
