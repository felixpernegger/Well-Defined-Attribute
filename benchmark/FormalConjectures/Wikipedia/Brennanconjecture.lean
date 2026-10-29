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
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Brennanconjecture.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false
-- tool: the delegations of integrals nest the checks of conditions deeper than the default 8.
set_option well_defined.maxConditionDepth 16


/-!
# Brennan's Conjecture

*Reference:*
- [Wikipedia](https://en.wikipedia.org/wiki/Brennan_conjecture)
- [arXiv:2409.15074](https://arxiv.org/abs/2409.15074)
- [arXiv:2512.09330](https://arxiv.org/abs/2512.09330)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Brennanconjecture.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace BrennanConjecture

open Complex Filter MeasureTheory Set Topology

-- port: new obligation, `‖z‖` on `ℂ` unfolds to `√(normSq z)`; old reported none.
@[well_defined by all_goals wd_lt_tactics]
def unitDisk : Set ℂ := {z | ‖z‖ < 1}

/-- The standard class $\mathcal{S}$ of normalised univalent functions on $\mathbb{D}$. -/
structure IsUnivalentNormalized (f : ℂ → ℂ) : Prop where
  analyticOn : AnalyticOn ℂ f unitDisk
  injOn      : InjOn f unitDisk
  map_zero   : f 0 = 0
  deriv_zero : deriv f 0 = 1

-- junk, benign: the body has `log (1 - r)` and `|log (1 - r)|⁻¹` for every `r` (`0 < 1 - r`,
-- `log (1 - r) ≠ 0`), independent of the arguments, but `𝓝[<] 1` only sees `r` close to `1⁻`
-- (old verdict of `brennan_universalSpectrum`/`Bounded`; the old dump dropped these conditions).
/-- $\beta_f(\tau) := \limsup_{r \to 1^-}
\frac{\log \int_{-\pi}^{\pi} |f'(re^{i\theta})|^\tau \, d\theta}{|\log(1-r)|}$ -/
@[well_defined if [∀ (r θ : ℝ), DifferentiableAt ℂ f (r • Complex.exp (Complex.I * (↑θ : ℂ))),
    ∀ (r θ : ℝ), (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) (deriv f (r • Complex.exp (Complex.I * (↑θ : ℂ)))),
    ∀ (r θ : ℝ), (0 : ℝ) ≤ ‖deriv f (r • Complex.exp (Complex.I * (↑θ : ℂ)))‖,
    ∀ (r θ : ℝ), ‖deriv f (r • Complex.exp (Complex.I * (↑θ : ℂ)))‖ = (0 : ℝ) → (0 : ℝ) ≤ τ,
    ∀ (r : ℝ), @MeasureTheory.Integrable ℝ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace (fun (θ : ℝ) ↦ ‖deriv f (r • Complex.exp (Complex.I * (↑θ : ℂ)))‖ ^ τ) (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (-Real.pi) Real.pi)),
    ∀ (r : ℝ), (0 : ℝ) < @MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (-Real.pi) Real.pi)) fun (θ : ℝ) ↦ ‖deriv f (r • Complex.exp (Complex.I * (↑θ : ℂ)))‖ ^ τ,
    Filter.IsBoundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) fun (r : ℝ) ↦ Real.log (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (-Real.pi) Real.pi)) fun (θ : ℝ) ↦ ‖deriv f (r • Complex.exp (Complex.I * (↑θ : ℂ)))‖ ^ τ) / |Real.log ((1 : ℝ) - r)|,
    Filter.IsCoboundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) fun (r : ℝ) ↦ Real.log (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (-Real.pi) Real.pi)) fun (θ : ℝ) ↦ ‖deriv f (r • Complex.exp (Complex.I * (↑θ : ℂ)))‖ ^ τ) / |Real.log ((1 : ℝ) - r)|]
  by
    all_goals try first | wd_conds | infer_instance
    all_goals try wd_eventually
    wd_pointwise]
noncomputable def integralMeansSpectrum (f : ℂ → ℂ) (τ : ℝ) : ℝ :=
  limsup
    (fun r => Real.log (∫ θ in Ioc (-Real.pi) Real.pi,
        ‖deriv f (r • exp (Complex.I * θ))‖ ^ τ) /
      |Real.log (1 - r)|)
    (𝓝[Iio 1] (1 : ℝ))

@[well_defined if [∀ (β : ℝ) (f : ℂ → ℂ), BrennanConjecture.IsUnivalentNormalized f → well_defined% (BrennanConjecture.integralMeansSpectrum f τ),
    Set.Nonempty (α := ℝ) {β : ℝ | ∃ (f : ℂ → ℂ), BrennanConjecture.IsUnivalentNormalized f ∧ β = BrennanConjecture.integralMeansSpectrum f τ},
    BddAbove (α := ℝ) {β : ℝ | ∃ (f : ℂ → ℂ), BrennanConjecture.IsUnivalentNormalized f ∧ β = BrennanConjecture.integralMeansSpectrum f τ}]
  by
    all_goals try first
       | wd_conds
       | infer_instance
       | (intros
          have := h_wd_1 0 _ ‹IsUnivalentNormalized _›
          casesm* _ ∧ _
          first | assumption | solve_by_elim | infer_instance)
    all_goals try wd_eventually
    wd_pointwise]
noncomputable def universalSpectrum (τ : ℝ) : ℝ :=
  sSup {β | ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧ β = integralMeansSpectrum f τ}

@[well_defined if [∀ (β : ℝ) (f : ℂ → ℂ), BrennanConjecture.IsUnivalentNormalized f → Bornology.IsBounded (f '' BrennanConjecture.unitDisk) → well_defined% (BrennanConjecture.integralMeansSpectrum f τ),
    Set.Nonempty (α := ℝ) {β : ℝ | ∃ (f : ℂ → ℂ), BrennanConjecture.IsUnivalentNormalized f ∧ Bornology.IsBounded (f '' BrennanConjecture.unitDisk) ∧ β = BrennanConjecture.integralMeansSpectrum f τ},
    BddAbove (α := ℝ) {β : ℝ | ∃ (f : ℂ → ℂ), BrennanConjecture.IsUnivalentNormalized f ∧ Bornology.IsBounded (f '' BrennanConjecture.unitDisk) ∧ β = BrennanConjecture.integralMeansSpectrum f τ}]
  by
    all_goals try first
       | wd_conds
       | infer_instance
       | (intros
          have := h_wd_1 0 _ ‹IsUnivalentNormalized _› ‹_›
          casesm* _ ∧ _
          first | assumption | solve_by_elim | infer_instance)
    all_goals try wd_eventually
    wd_pointwise]
noncomputable def universalSpectrumBounded (τ : ℝ) : ℝ :=
  sSup {β | ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧
    Bornology.IsBounded (f '' unitDisk) ∧ β = integralMeansSpectrum f τ}

@[category API, AMS 30]
theorem universalSpectrumBounded_le (τ : ℝ) :
    universalSpectrumBounded τ ≤ universalSpectrum τ := by
  apply csSup_le_csSup
  · sorry
  · sorry
  · rintro β ⟨f, hf, _, rfl⟩; exact ⟨f, hf, rfl⟩

@[category test, AMS 30]
theorem integralMeansSpectrum_id (τ : ℝ) : integralMeansSpectrum id τ = 0 := by
  sorry

/-- Brennan's conjecture, part 1: $B(-2) = 1$. -/
@[category research open, AMS 30]
theorem brennan_universalSpectrum :
    universalSpectrum (-2) = 1 := by
  sorry

-- junk, benign: the obligations of `integralMeansSpectrum` are demanded for every `r` (`0 < 1 - r`,
-- `log (1 - r) ≠ 0`, integrability), but `𝓝[<] 1` only sees `r` close to `1⁻`; `‖f'‖ ^ (-2)` at
-- `f' = 0` is excluded by univalence; the universal spectrum is finite (known bounds), so the
-- `sSup` is meaningful.
#well_defined_obligations brennan_universalSpectrum
attribute [well_defined by all_goals try wd_eventually] brennan_universalSpectrum

/-- Brennan's conjecture, part 2: $B_b(-2) = 1$. -/
@[category research open, AMS 30]
theorem brennan_universalSpectrumBounded :
    universalSpectrumBounded (-2) = 1 := by
  sorry

-- junk, benign: the obligations of `integralMeansSpectrum` are demanded for every `r` (`0 < 1 - r`,
-- `log (1 - r) ≠ 0`, integrability), but `𝓝[<] 1` only sees `r` close to `1⁻`; `‖f'‖ ^ (-2)` at
-- `f' = 0` is excluded by univalence; the universal spectrum is finite (known bounds), so the
-- `sSup` is meaningful.
#well_defined_obligations brennan_universalSpectrumBounded
attribute [well_defined by all_goals try wd_eventually] brennan_universalSpectrumBounded

/-- Brennan's conjecture, part 3: $B(-2) = B_b(-2)$. -/
@[category API, AMS 30]
theorem brennan_spectra_eq :
    universalSpectrum (-2) = universalSpectrumBounded (-2) := by
  rw [brennan_universalSpectrum, brennan_universalSpectrumBounded]

/-- Brennan's conjecture: $B(-2) = B_b(-2) = 1$. -/
@[category API, AMS 30]
theorem brennan :
    universalSpectrum (-2) = 1 ∧ universalSpectrumBounded (-2) = 1 :=
  ⟨brennan_universalSpectrum, brennan_universalSpectrumBounded⟩

end BrennanConjecture
