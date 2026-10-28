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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/145355.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Factorial distance to nearest square

The sequence is defined as
$$a(n) =
\mathrm{round}\left(\frac{\mathrm{round}(\sqrt{n!})}{\left|(\mathrm{round}(\sqrt{n!}))^2 -
n!\right|}\right)$$
for $n \ge 2$.

*References:*
- [A145355](https://oeis.org/A145355)
-/

/-! Mirrored from `FormalConjectures/OEIS/145355.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA145355

open Real

/-- The sequence $a(n) = \mathrm{round}(\mathrm{round}(\sqrt{n!})/|(\mathrm{round}(\sqrt{n!}))^2 - n!|)$. -/
@[well_defined if [(0 : ℝ) ≤ (↑n.factorial : ℝ),
    |HPow.hPow (α := ℝ) (↑(round √(↑n.factorial : ℝ)) : ℝ) (2 : ℕ) - (↑n.factorial : ℝ)| ≠ (0 : ℝ),
    (0 : ℤ) ≤ round ((↑(round √(↑n.factorial : ℝ)) : ℝ) / |HPow.hPow (α := ℝ) (↑(round √(↑n.factorial : ℝ)) : ℝ) (2 : ℕ) - (↑n.factorial : ℝ)|)]]
noncomputable def a (n : ℕ) : ℕ :=
  let fact_r : ℝ := Nat.cast (Nat.factorial n)
  let r_int : ℤ := round (sqrt fact_r)
  let r_real : ℝ := Int.cast r_int
  let den_val : ℝ := abs (r_real ^ 2 - fact_r)
  (round (r_real / den_val)).toNat

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  delta a
  norm_num [((Int.floor_eq_iff.mpr _) : _ = (1 : ℤ)), ← not_lt, false, round_eq, Real.sqrt_lt',
    ← lt_sub_iff_add_lt]

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by
  delta a
  norm_num only [Nat.factorial, round_eq, ((Int.floor_eq_iff.2 _) : _ = (2 : ℤ)), Int.toNat,
    ← not_lt, true, abs_of_neg, ← lt_sub_iff_add_lt, Real.sqrt_lt, and_self_iff]

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by
  delta a
  norm_num [Int.toNat, show round (sqrt 24) = 5 by
    norm_num only [← not_lt, false, round_eq, true, Real.sqrt_lt', Int.floor_eq_iff,
      ← lt_sub_iff_add_lt, and_self], round_eq, false, Nat.factorial]

/-- Value of the sequence `a` at 5. -/
@[category test, AMS 11]
theorem a_5 : a 5 = 11 := by
  delta a
  norm_num [((Int.floor_eq_iff.2 _) : _ = (11 : ℤ)), round_eq, ← not_lt, Int.toNat,
    ← lt_sub_iff_add_lt, Real.sqrt_lt]

/--
This sequence suggests that the distance between a factorial and the closest power is
tightly bounded.
-/
@[category research open, AMS 11]
theorem conjecture : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → a n ≤ C := by
  sorry

#well_defined_obligations conjecture
-- port: the conditions of `a` arrive as three goals instead of one conjunction.
attribute [well_defined by
  all_goals
    have h1 : (0 : ℝ) ≤ (round √(n.factorial : ℝ) : ℝ) := by
      rw [round_eq]; exact_mod_cast Int.floor_nonneg.2 (by positivity)
  all_goals try first
    | positivity
    | (rw [round_eq]
       apply Int.floor_nonneg.2
       have := div_nonneg h1 (abs_nonneg ((round √(n.factorial : ℝ) : ℝ) ^ 2 - n.factorial))
       linarith)
  -- sorry: for `n ≥ 2`, `n!` is no square (Bertrand: a prime `p ∈ (n / 2, n]` divides `n!`
  -- exactly once), so `round √n! ^ 2 ≠ n!`.
  all_goals sorry
  ] conjecture

end OeisA145355
