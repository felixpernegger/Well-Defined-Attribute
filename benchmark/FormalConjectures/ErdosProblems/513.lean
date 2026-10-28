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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/513.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 513

*Reference:*
 - [erdosproblems.com/513](https://www.erdosproblems.com/513)
 - [ClHa64] Clunie, J. and Hayman, W. K., The maximum term of a power series. J. Analyse Math.
  (1964), 143-186.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/513.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Nat Real
open Filter Polynomial

namespace Erdos513

-- port: the trivial dumped conditions `0 ≤ normSq …` (from `‖·‖ = √(normSq ·)`) dropped and
-- proved, with `(n ! : ℝ) ≠ 0`.
@[well_defined if [∀ (n : ℕ), ContDiffAt ℂ (↑n : WithTop ℕ∞) f (0 : ℂ),
    BddAbove (α := ℝ) (Set.range fun (n : ℕ) ↦ ‖iteratedDeriv n f (0 : ℂ) * (↑(↑n ! : ℝ)⁻¹ : ℂ) * (↑r : ℂ) ^ n‖),
    Nonempty { z : ℂ // ‖z‖ = r },
    BddAbove (α := ℝ) (Set.range fun (z : { z : ℂ // ‖z‖ = r }) ↦ ‖f (↑z : ℂ)‖),
    ⨆ (z : { z : ℂ // ‖z‖ = r }), ‖f (↑z : ℂ)‖ ≠ (0 : ℝ)]
  by all_goals try first | exact Complex.normSq_nonneg _ | positivity | wd_conds]
noncomputable def ratio (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (⨆ n, ‖iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * r ^ n‖) / (⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖)

/-- Let `f` be a transcendental entire function. What is the greatest possible value of
`liminf (fun r : ℝ => ratio r f) atTop`? -/
@[category research open, AMS 30]
theorem erdos_513 : answer(sorry) =
    ⨆ f : {f : ℂ → ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f},
    (liminf (fun r : ℝ => ratio r f) atTop) := by
  sorry

#well_defined_obligations erdos_513
attribute [well_defined by all_goals try wd_eventually] erdos_513

/-- For all transcendental entire function `f`, `liminf (fun r : ℝ => ratio r f) atTop ≤ 2 / π - c`
for some `c > 0`. This is proved in [ClHa64]. -/
@[category research solved, AMS 30]
theorem erdos_513.variants.upper_bound : ∃ c > 0,
    ⨆ f : {f : ℂ → ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f},
    (liminf (fun r : ℝ => ratio r f) atTop) ≤ 2 / π - c := by
  sorry

#well_defined_obligations erdos_513.variants.upper_bound
attribute [well_defined by all_goals try wd_eventually] erdos_513.variants.upper_bound

/-- For all transcendental entire function `f`, `liminf (fun r : ℝ => ratio r f) atTop > 1 / 2`. -/
@[category research solved, AMS 30]
theorem erdos_513.variants.lower_bound :
    ⨆ f : {f : ℂ → ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f},
    (liminf (fun r : ℝ => ratio r f) atTop) > 1 / 2 := by
  sorry

#well_defined_obligations erdos_513.variants.lower_bound
attribute [well_defined by all_goals try wd_eventually] erdos_513.variants.lower_bound

end Erdos513
