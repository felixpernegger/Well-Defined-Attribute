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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/68.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 68

*Reference:* [erdosproblems.com/68](https://www.erdosproblems.com/68)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/68.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos68

/--
Is
$$\sum_{n=2}^\infty \frac{1}{n!-1}$$
irrational?
-/
@[category research open, AMS 11]
theorem erdos_68 :
    answer(sorry) ↔ Irrational (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) := by
  sorry

#well_defined_obligations erdos_68
attribute [well_defined by
  · intro h
    have : (2:ℝ) ≤ (n + 2).factorial := by
      exact_mod_cast le_trans (by omega) (Nat.self_le_factorial (n + 2))
    linarith
  · -- sorry: `(n+2)! - 1 ≥ (n+2)!/2`, so the terms are at most `2/(n+2)!` (exponential series).
    sorry
  ] erdos_68

/--
$$\sum_{n=2}^\infty \frac{1}{n!-1} = \sum_{n=2}^\infty \sum_{k=1}^\infty \frac{1}{(n!)^k}$$
-/
@[category textbook, AMS 11]
theorem sum_factorial_inv_eq_geometric :
    let f (n k : ℕ) : ℝ := 1 / ((n + 2).factorial : ℝ) ^ (k + 1)
    ∑' n : ℕ, (1 : ℝ) / ((n + 2).factorial - 1) = ∑' n : ℕ, ∑' k : ℕ, f n k := by
  intro f
  apply tsum_congr
  intro n
  symm
  -- The inner sum is a geometric series with ratio r = ((n + 2)!)⁻¹.
  set r : ℝ := ((n + 2).factorial : ℝ)⁻¹ with hr_def
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ (by simp)
  -- Geometric series: HasSum (fun k ↦ r ^ k) ((1 - r)⁻¹)
  have hgeom := hasSum_geometric_of_lt_one hr_nonneg hr_lt_one
  -- Multiply by r to shift the index: HasSum (fun k ↦ r * r ^ k) (r * (1 - r)⁻¹)
  have hshift := hgeom.mul_left r
  -- Each summand satisfies f n k = r * r ^ k.
  have hf_eq : ∀ k, f n k = r * r ^ k := fun k => by simp only [f, hr_def]; ring
  -- Evaluate ∑' k, f n k = r * (1 - r)⁻¹ = 1 / ((n + 2)! - 1).
  exact ((hshift.congr_fun hf_eq).tsum_eq.trans (by simp only [hr_def]; field_simp))

#well_defined_obligations sum_factorial_inv_eq_geometric
attribute [well_defined by
  all_goals try wd_arith
  · intro h
    have : (2:ℝ) ≤ (n + 2).factorial := by
      exact_mod_cast le_trans (by omega) (Nat.self_le_factorial (n + 2))
    linarith
  -- sorry: the series are dominated by `2/(n+2)!` and geometric series of ratio `1/(n+2)! ≤ 1/2`.
  all_goals sorry
  ] sum_factorial_inv_eq_geometric

end Erdos68
