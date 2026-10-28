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

-- port: ported from `Archive/benchmark/FormalConjectures/OptimizationConstants/1a.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!
# Tao's Optimization constant 1a / An autocorrelation constant related to Sidon sets

*References:*
- [Tao's optimization constant 1a](https://teorth.github.io/optimizationproblems/constants/1a.html)
- [M2010] Matolcsi, Máté, and Carlos Vinuesa. "Improved bounds on the supremum of autoconvolutions."
  Journal of mathematical analysis and applications 372.2 (2010): 439-447. [arXiv:0907.1379](https://arxiv.org/abs/0907.1379)
- [Y2026] Yuksekgonul, Mert et al., "Learning to Discover at Test Time," 2026, [arXiv:2601.16175](https://arxiv.org/abs/2601.16175)
- [T2026] Together AI, "EinsteinArena-new-SOTA: State-of-the-art results on open math problems,"
  2026, [GitHub](https://github.com/togethercomputer/EinsteinArena-new-SOTA)
- [PBV2026] Piterbarg, Andrei, Jai Bajaj, and Derrick Vincent. "A multi-scale arcsine lower bound
  for the Sidon autocorrelation constant $C_{1a}$," 2026,
  [GitHub](https://github.com/AndreiPiterbarg/sidon-autocorrelation)
-/

/-! Mirrored from `FormalConjectures/OptimizationConstants/1a.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OptimizationConstants/RESULTS.md` for the triage. -/

open MeasureTheory Set

namespace Constant1a

-- port: a helper for the well-definedness proof of `C1a` (in old a `have` in its
-- `well_defined_iff`).
/-- The autoconvolution integrand of a square-integrable function is integrable (Hölder). -/
theorem autoconvolution_integrable : ∀ f : ℝ → ℝ, MemLp f 2 → ∀ t : ℝ,
    Integrable (fun x ↦ f (t - x) * f x) := by
  intro f hf t
  have h1 : MemLp (fun x => f (t - x)) 2 :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
  exact h1.integrable_mul hf (p := 2) (q := 2)

/-- **Tao's Optimization constant 1a / An autocorrelation constant related to Sidon sets**:
The largest constant $C$ such that
$$\max_{-1/2 \le t \le 1/2} \int_{\mathbb{R}} f(t - x) f(x)\,dx
  \ge C \left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2$$
for all nonnegative $f \colon \mathbb{R} \to \mathbb{R}$.

The inequality is only required for square-integrable $f$. This does not change the constant
(see [M2010, §2]), and it guarantees that every autoconvolution integral exists and that the
supremum over $t$ is finite.
This number is related to the maximal size of Sidon sets in additive combinatorics. -/
-- Every autoconvolution is integrable and bounded by `‖f‖₂²` (Hölder), `C = 0` qualifies (the
-- integrals are nonnegative), and the indicator of `[-1/4, 1/4]` bounds every `C` by `2`.
-- port: the proof of old's `well_defined_iff : C1a if []`, one bullet per obligation.
@[well_defined by
  all_goals have hint := autoconvolution_integrable
  all_goals try infer_instance
  · rename_i hf
    exact ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  · apply hint; assumption
  · exact ⟨_, 0, by norm_num, rfl⟩
  · rename_i hf0 hf
    refine ⟨(∫ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)), ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have h2 : MemLp f (ENNReal.ofReal 2) := by simpa using hf
    have h1 : MemLp (fun x => f (t - x)) (ENNReal.ofReal 2) :=
      h2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
    have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun x => hf0 (t - x)) (Filter.Eventually.of_forall hf0) h1 h2
    rwa [integral_sub_left_eq_self (fun x => f x ^ (2 : ℝ)) volume t] at this
  · refine ⟨0, fun f hf _ => ?_⟩
    rw [zero_mul]
    exact Real.sSup_nonneg (by
      rintro _ ⟨t, _, rfl⟩
      exact integral_nonneg fun x => mul_nonneg (hf _) (hf _))
  · refine ⟨2, fun C hC => ?_⟩
    set g : ℝ → ℝ := (Icc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => (1 : ℝ)) with hg
    have g0 : 0 ≤ g := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have g1 : ∀ x, g x ≤ 1 := fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
    have gL : MemLp g 2 :=
      memLp_indicator_const 2 measurableSet_Icc 1 (Or.inr measure_Icc_lt_top.ne)
    have gI : Integrable g :=
      memLp_one_iff_integrable.1 (memLp_indicator_const 1 measurableSet_Icc 1
        (Or.inr measure_Icc_lt_top.ne))
    have hI : ∫ x in (-1 / 4 : ℝ)..(1 / 4), g x = 1 / 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        setIntegral_congr_fun measurableSet_Ioc
          (fun x hx => Set.indicator_of_mem (Ioc_subset_Icc_self hx) _)]
      simp
      norm_num
    have hS : sSup {x | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∫ (x : ℝ), g (t - x) * g x = x} ≤ 1 / 2 :=
      csSup_le ⟨_, 0, by norm_num, rfl⟩ (by
        rintro _ ⟨t, _, rfl⟩
        calc ∫ x, g (t - x) * g x ≤ ∫ x, g x :=
              integral_mono (hint g gL t) gI (fun x => mul_le_of_le_one_left (g0 x) (g1 (t - x)))
          _ = 1 / 2 := by
              rw [hg, integral_indicator_const _ measurableSet_Icc]
              simp
              norm_num)
    have := hC g0 gL
    rw [hI] at this
    nlinarith]
noncomputable def C1a : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}}

/-- A lower bound, proven by Matolcsi-Vinuesa in [M2010]. -/
@[category research solved, AMS 5 11 26]
theorem c1a_lower_bound : 1.2748 ≤ C1a := by
  sorry

#well_defined_obligations c1a_lower_bound
attribute [well_defined] c1a_lower_bound

/-- An upper bound, proven by Yuksekgonul et al. in [Y2026]. -/
@[category research solved, AMS 5 11 26]
theorem c1a_upper_bound : C1a ≤ 1.5029 := by
  sorry

#well_defined_obligations c1a_upper_bound
attribute [well_defined] c1a_upper_bound

/-- How can the best known upper bound $1.502862$ of [T2026] be improved? -/
@[category research open, AMS 5 11 26]
theorem mem_Ico_c1a : answer(sorry) ∈ Set.Ico C1a 1.502862 := by
  sorry

#well_defined_obligations mem_Ico_c1a
attribute [well_defined] mem_Ico_c1a

/-- How can the best known lower bound $1.292$ of [PBV2026] be improved? -/
@[category research open, AMS 5 11 26]
theorem mem_Ioc_c1a : answer(sorry) ∈ Set.Ioc 1.292 C1a := by
  sorry

#well_defined_obligations mem_Ioc_c1a
attribute [well_defined] mem_Ioc_c1a

/-- What is the exact value of the constant? -/
@[category research open, AMS 5 11 26]
theorem c1a_eq : C1a = answer(sorry) := by
  sorry

#well_defined_obligations c1a_eq
attribute [well_defined] c1a_eq

-- TODO: Formalise relationship to Sidon sets.
-- TODO: State results from https://arxiv.org/abs/2602.07292

end Constant1a
