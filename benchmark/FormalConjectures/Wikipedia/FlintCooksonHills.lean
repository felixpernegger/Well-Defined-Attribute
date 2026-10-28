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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/FlintCooksonHills.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Convergence of the Flint Hills and Cookson Hills series

*References:*
- [Wikipedia: Examples of numerical series](https://en.wikipedia.org/wiki/Series_(mathematics)#Examples_of_numerical_series)
- [MathWorld: Flint Hills Series](https://mathworld.wolfram.com/FlintHillsSeries.html)
- [Alekseyev, On the Flint Hills series](https://doi.org/10.48550/arXiv.1104.5100)
- [MathWorld: Cookson Hills Series](https://mathworld.wolfram.com/CooksonHillsSeries.html)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/FlintCooksonHills.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace FlintCooksonHills

/--
The Flint Hills series summing $csc(n)^2 / n^3$ from $n=1$ to $\infty$ converges.
(Note that we 0-index the series below.)
-/
@[category research open, AMS 40]
theorem flint_hills_series_converges :
    answer(sorry) ↔
      Summable (fun n : ℕ =>
        1 / ((((n + 1) : ℝ)^3) * (Real.sin (n + 1)^2))) := by
  sorry

#well_defined_obligations flint_hills_series_converges
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  apply mul_ne_zero (by positivity)
  apply pow_ne_zero
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hk
    linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  apply irrational_pi
  refine ⟨((x + 1 : ℚ) / k), ?_⟩
  push_cast
  field_simp
  linarith
  ] flint_hills_series_converges

/--
The Cookson Hills series summing $sec(n)^2 / n^3$ from $n=1$ to $\infty$ converges.
-/
@[category research open, AMS 40]
theorem cookson_hills_series_converges :
    answer(sorry) ↔
      Summable (fun n : ℕ =>
        1 / ((((n + 1) : ℝ)^3) * (Real.cos (n + 1)^2))) := by
  sorry

#well_defined_obligations cookson_hills_series_converges
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  apply mul_ne_zero (by positivity)
  apply pow_ne_zero
  intro h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
  have hk0 : (2 * k + 1 : ℝ) ≠ 0 := by
    have : (2 * k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  apply irrational_pi
  refine ⟨(2 * (x + 1 : ℚ)) / (2 * k + 1), ?_⟩
  push_cast
  field_simp
  linarith
  ] cookson_hills_series_converges

end FlintCooksonHills
