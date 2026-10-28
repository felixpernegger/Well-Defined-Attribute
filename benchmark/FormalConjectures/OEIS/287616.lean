/-
Copyright 2025 The Formal Conjectures Authors.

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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/287616.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!
# Sum of a triangular number, a generalized pentagonal number, and a generalized heptagonal number

Any nonnegative integer can be written as $x(x+1)/2 + y(3y+1)/2 + z(5z+1)/2$ with $x, y, z$
nonnegative integers.

Zhi-Wei Sun has offered a USD 135 prize for the first proof of this conjecture.

*References:*
- [A287616](https://oeis.org/A287616)
- Zhi-Wei Sun, "Universal sums of three quadratic polynomials", arXiv:1502.03056 [math.NT]
-/

/-! Mirrored from `FormalConjectures/OEIS/287616.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA287616

/-- The predicate that `n` can be written as $x(x+1)/2 + y(3y+1)/2 + z(5z+1)/2$ for
nonnegative integers $x, y, z$. -/
-- `x (x + 1)`, `y (3 y + 1)` and `z (5 z + 1)` are even.
@[well_defined by
  all_goals first
    | exact (Nat.even_mul_succ_self x).two_dvd
    | (rw [Nat.dvd_iff_mod_eq_zero]
       rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
       done)
    | (rw [Nat.dvd_iff_mod_eq_zero]
       rcases Nat.mod_two_eq_zero_or_one z with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
       done)]
def A (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x * (x + 1) / 2 + y * (3 * y + 1) / 2 + z * (5 * z + 1) / 2

@[category test, AMS 11]
theorem a_0 : A 0 :=
  ⟨0, 0, 0, by norm_num⟩

@[category test, AMS 11]
theorem a_1 : A 1 :=
  ⟨1, 0, 0, by norm_num⟩

@[category test, AMS 11]
theorem a_2 : A 2 :=
  ⟨0, 1, 0, by norm_num⟩

@[category test, AMS 11]
theorem a_3 : A 3 :=
  ⟨2, 0, 0, by norm_num⟩

@[category test, AMS 11]
theorem a_4 : A 4 :=
  ⟨1, 0, 1, by norm_num⟩

/--
**Zhi-Wei Sun's Conjecture (A287616)**: Any nonnegative integer can be written as the sum of
a triangular number $x(x+1)/2$, a generalized pentagonal number $y(3y+1)/2$, and a generalized
heptagonal number $z(5z+1)/2$, where $x, y, z$ are nonnegative integers.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) : A n := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA287616
