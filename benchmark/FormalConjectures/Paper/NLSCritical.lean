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
module

public import FormalConjecturesUtil
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/Paper/NLSCritical.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! Mirrored from `FormalConjectures/Paper/NLSCritical.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Paper/RESULTS.md` for the triage. -/

@[expose] public section

/-!
# Energy-critical NLS in three dimensions.

This file states an a priori estimate for the energy-critical nonlinear Schrödinger equation on $ℝ^3$.
By 'soft' arguments, this bound implies global well-posedness in the energy space, scattering,
asymptotic completeness, and uniform regularity (all of which are less elementary to state).
This is remarked on p. 770 and p. 793 in the referenced article which first proved the a priori bound.

The main theorem is:
- `NLS_apriori`: a bound on the space-time $L^10$ norm in terms of the initial energy for local
  smooth solutions to the NLS equation.

## References
* [Colliander, Keel, Staffilani, Takaoka, Tao](https://doi.org/10.4007/annals.2008.167.767),
  Annals of Mathematics 167 (2008) proves the a priori estimate, and thereby, global well-posedness.
-/

open Set ContDiff EuclideanGeometry Laplacian MeasureTheory

namespace NLSCritical

/--
A smooth solution to the NLS equation on the time interval $[-l, l]$.
We additionally require that $x ↦ u(t,x)$ is Schwartz for all $t$ in the interval.
-/
structure LocalSchwartzSolution (l : ℝ) where
  u : ℝ → ℝ^3 → ℂ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (-l) l ×ˢ univ)
  schwartz : ∀ t ∈ Icc (-l) l, ∃ f : (SchwartzMap (ℝ^3) ℂ), u t = f
  L10_loc : IntegrableOn (fun t ↦ (∫ x, ‖u t x‖^10)) (Icc (-l) l)
  C0H1 : ∃ v : C(ℝ, ℝ^3 →₂[volume] ℝ^3 →L[ℝ] ℂ), ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (u t ·) x = v t x
  solution : ∀ t ∈ Icc (-l) l, ∀ x, Complex.I * (deriv (u · x) t) + Δ (u t) x = ‖u t x‖^4 * (u t x)

/--
The Hamiltonian of the energy-critical NLS in $ℝ^3$.
-/
-- port: the dumped condition `∀ x, 0 ≤ Complex.normSq (u x)` (of `‖u x‖`) is proved, not assumed.
@[well_defined if [∀ (x : ℝ^(3 : ℕ)), DifferentiableAt ℝ u x,
    @Integrable ℝ _ _ _ MeasureSpace.toMeasurableSpace (fun (x : ℝ^(3 : ℕ)) ↦ (1 / 2 : ℝ) * Norm.norm (E := ℝ^(3 : ℕ) →L[ℝ] ℂ) (fderiv ℝ u x) ^ (2 : ℕ) + (1 / 6 : ℝ) * ‖u x‖ ^ (6 : ℕ)) volume]
  by all_goals try first
    | wd_conds
    | infer_instance
    | (intros; exact Complex.normSq_nonneg _)
    | exact Filter.Eventually.of_forall fun x =>
        ⟨two_ne_zero, h_wd_1 x, by norm_num, Complex.normSq_nonneg _⟩
    | exact Filter.Eventually.of_forall fun x => ⟨two_ne_zero, h_wd_1 x, by norm_num⟩]
noncomputable def energy (u : ℝ^3 → ℂ) : ℝ :=
  ∫ x, (1 / 2) * ‖fderiv ℝ u x‖^2 + (1 / 6) * ‖u x‖^6

/--
The space-time $L^10$ norm, restricted to the time interval $[-l,l]$.
-/
-- port: the dumped condition `∀ t x, 0 ≤ Complex.normSq (u t x)` (of `‖u t x‖`) is proved, not
-- assumed.
@[well_defined if [∀ (t : ℝ), @Integrable ℝ _ _ _ MeasureSpace.toMeasurableSpace (fun (x : ℝ^(3 : ℕ)) ↦ ‖u t x‖ ^ (10 : ℕ)) volume,
    @Integrable ℝ _ _ _ MeasureSpace.toMeasurableSpace (fun (t : ℝ) ↦ @integral _ _ _ _ MeasureSpace.toMeasurableSpace volume fun (x : ℝ^(3 : ℕ)) ↦ ‖u t x‖ ^ (10 : ℕ)) (Measure.restrict volume (Icc (-l) l))]
  by all_goals try first
    | wd_conds
    | infer_instance
    | (intros; exact Complex.normSq_nonneg _)
    | exact Filter.Eventually.of_forall fun _ => Complex.normSq_nonneg _
    | exact Filter.Eventually.of_forall fun t =>
        ⟨inferInstance, Filter.Eventually.of_forall fun _ => Complex.normSq_nonneg _, h_wd_1 t⟩
    | exact Filter.Eventually.of_forall fun t => ⟨inferInstance, h_wd_1 t⟩]
noncomputable def L10_local (l : ℝ) (u : ℝ → ℝ^3 → ℂ) :=
  ∫ t in Icc (-l) l, (∫ x, ‖u t x‖^10)

/--
The $L^10_{t,x}$ a priori estimate for local schwartz solutions.
-/
@[category research solved, AMS 35]
theorem NLS_apriori :
    ∃ f : ℝ → ℝ, ∀ l > 0, ∀ s : LocalSchwartzSolution l,
    L10_local l s.u ≤ f (energy (s.u 0)) := by
  sorry

-- junk, benign: `L10_local l s.u` asks the inner integral `∫ x, ‖u t x‖ ^ 10` to be integrable for
-- every `t : ℝ`, but `s.u t` is arbitrary outside `[-l, l]`; the outer integral only runs over
-- `Icc (-l) l`, where `u t` is Schwartz (and `L10_loc` gives the outer integrability), so the junk
-- `0` outside is never seen. `energy (s.u 0)` is defined: `s.u 0` is Schwartz (`0 ∈ [-l, l]`).
#well_defined_obligations NLS_apriori
attribute [well_defined] NLS_apriori

end NLSCritical
