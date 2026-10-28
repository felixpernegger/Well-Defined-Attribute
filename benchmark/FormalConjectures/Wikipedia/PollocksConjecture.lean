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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/PollocksConjecture.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Pollock's (tetrahedral numbers) conjecture

Every positive integer is the sum of at most 5 tetrahedral numbers.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Pollock%27s_conjectures)
- [A797](https://oeis.org/A797)
- L. E. Dickson, *History of the Theory of Numbers, Vol. II: Diophantine Analysis*, Dover (2005), pp. 22–23
- Frederick Pollock, *On the extension of the principle of Fermat's theorem on the polygonal numbers to the higher order of series whose ultimate differences are constant*, Abstracts of the Papers Communicated to the Royal Society of London **5** (1850), 922–924
- H. E. Salzer and N. Levine, *Table of integers not exceeding 100000 that are not expressible as the sum of four tetrahedral numbers*, Math. Comp. **12** (1958), 141–144
- [MathWorld: Pollock's Conjecture](https://mathworld.wolfram.com/PollocksConjecture.html)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/PollocksConjecture.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace PollocksConjecture

open scoped BigOperators

/-  ## Definitions -/

/-- The $n$-th tetrahedral number: $T_n = \frac{n(n+1)(n+2)}{6}$. -/
@[well_defined if [(6 : ℕ) ∣ n * (n + (1 : ℕ)) * (n + (2 : ℕ))]
  by all_goals try wd_conds]
def tetrahedral (n : ℕ) : ℕ :=
  n * (n + 1) * (n + 2) / 6

/-  ## Auxiliary definition -/

-- port: a helper for the well-definedness proof of `NotSumOfFourTetrahedral` (in old part of
-- the statements' proofs).
/-- `n (n + 1) (n + 2)` is divisible by `6`. -/
theorem six_dvd_tetrahedral_numerator (m : ℕ) : 6 ∣ m * (m + 1) * (m + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have h := Nat.mod_lt m (show 6 > 0 by norm_num)
  interval_cases hm : m % 6 <;> simp [Nat.mul_mod, Nat.add_mod, hm]

/-- The set of natural numbers that are **not** a sum of $4$ tetrahedral numbers. -/
@[well_defined by intro x _; exact six_dvd_tetrahedral_numerator _]
def NotSumOfFourTetrahedral : Set ℕ :=
  {N : ℕ | ∀ f : Fin 4 → ℕ, N ≠ ∑ i, tetrahedral (f i)}

/-  ## Statements -/

/--
Pollock's (tetrahedral numbers) conjecture:
every integer is the sum of at most $5$ tetrahedral numbers.
-/
@[category research open, AMS 11]
theorem pollock_tetrahedral (N : ℕ) :
    ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i) := by
  sorry

#well_defined_obligations pollock_tetrahedral
-- port: the proof of `6 ∣ m (m + 1) (m + 2)` moved to `six_dvd_tetrahedral_numerator`.
attribute [well_defined by
  all_goals (intros; exact six_dvd_tetrahedral_numerator _)
  ] pollock_tetrahedral

/--
Salzer–Levine strengthening (as stated on Wikipedia/OEIS):
there are exactly $241$ integers that are not a sum of $4$ tetrahedral numbers, and the largest is $343867$.
-/
@[category research open, AMS 11]
theorem pollock_tetrahedral.salzer_levine :
    IsGreatest NotSumOfFourTetrahedral 343867 := by
  sorry

#well_defined_obligations pollock_tetrahedral.salzer_levine
-- port: no obligations left (`6 ∣ …` is proved once, in `NotSumOfFourTetrahedral`).
attribute [well_defined] pollock_tetrahedral.salzer_levine

/-- As stated on Wikipedia/OEIS (A797), the set of exceptions has cardinality $241$. -/
@[category textbook, AMS 11]
theorem pollock_tetrahedral.ncard_exceptions :
    type_of% pollock_tetrahedral.salzer_levine ↔
    NotSumOfFourTetrahedral.ncard = 241 := by
  sorry

-- junk, benign: if the exceptions were infinite, `ncard = 0 ≠ 241` and `IsGreatest` fails too, so
-- both sides are false, as intended. (`tetrahedral` is fine: `6 ∣ n (n + 1) (n + 2)`.)
#well_defined_obligations pollock_tetrahedral.ncard_exceptions
attribute [well_defined] pollock_tetrahedral.ncard_exceptions

end PollocksConjecture
