/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.Pointwise
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.InnerRegular
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/PrekopaLeindler.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `PrekopaLeindler`

Mirrored from `LiveLeanTriathlonSorry/PrekopaLeindler/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

open ENNReal MeasureTheory Pointwise Real Set Filter MeasurableSet

@[well_defined if [∀ (x : EuclideanSpace ℝ (Fin (1 : ℕ))), (0 : ℝ) ≤ f x,
    ∀ (x : EuclideanSpace ℝ (Fin (1 : ℕ))), f x = (0 : ℝ) → (0 : ℝ) ≤ (1 : ℝ) - t,
    ∀ (y : EuclideanSpace ℝ (Fin (1 : ℕ))), (0 : ℝ) ≤ g y,
    ∀ (y : EuclideanSpace ℝ (Fin (1 : ℕ))), g y = (0 : ℝ) → (0 : ℝ) ≤ t]
  by all_goals try wd_conds]
abbrev PL_dim1_cond (t : ℝ) (f g h : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  (x y : EuclideanSpace ℝ (Fin 1)) → (f x) ^ (1 - t) * (g y) ^ t ≤ h (x + y)

@[well_defined if [@Integrable ℝ _ _ _ MeasureSpace.toMeasurableSpace (fun (x : EuclideanSpace ℝ (Fin (1 : ℕ))) ↦ f x) volume,
    (0 : ℝ) ≤ @integral _ _ _ _ MeasureSpace.toMeasurableSpace volume fun (x : EuclideanSpace ℝ (Fin (1 : ℕ))) ↦ f x,
    (@integral _ _ _ _ MeasureSpace.toMeasurableSpace volume fun (x : EuclideanSpace ℝ (Fin (1 : ℕ))) ↦ f x) = (0 : ℝ) → (0 : ℝ) ≤ (1 : ℝ) - t,
    @Integrable ℝ _ _ _ MeasureSpace.toMeasurableSpace (fun (y : EuclideanSpace ℝ (Fin (1 : ℕ))) ↦ g y) volume,
    (0 : ℝ) ≤ @integral _ _ _ _ MeasureSpace.toMeasurableSpace volume fun (y : EuclideanSpace ℝ (Fin (1 : ℕ))) ↦ g y,
    (@integral _ _ _ _ MeasureSpace.toMeasurableSpace volume fun (y : EuclideanSpace ℝ (Fin (1 : ℕ))) ↦ g y) = (0 : ℝ) → (0 : ℝ) ≤ t,
    (0 : ℝ) ≤ (1 : ℝ) - t,
    (1 : ℝ) - t = (0 : ℝ) → (0 : ℝ) ≤ (1 : ℝ) - t,
    (0 : ℝ) ≤ t,
    t = (0 : ℝ) → (0 : ℝ) ≤ t,
    @Integrable ℝ _ _ _ MeasureSpace.toMeasurableSpace (fun (x : EuclideanSpace ℝ (Fin (1 : ℕ))) ↦ h x) volume]
  by all_goals try wd_conds]
abbrev PL_dim1_conclusion (t : ℝ) (f g h : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  (∫ x, f x) ^ (1 - t) * (∫ y, g y) ^ t ≤ (1 - t) ^ (1 - t) * t ^ t * (∫ x, h x)

@[AMS 28]
lemma prekopa_leindler_dim1
    {t : ℝ} (h0t : 0 < t) (ht1 : t < 1) {f g h : EuclideanSpace ℝ (Fin 1) → ℝ} (hf_nonneg : 0 ≤ f)
    (hf_integrable : Integrable f) (hg_nonneg : 0 ≤ g) (hg_integrable : Integrable g)
    (hh_nonneg : 0 ≤ h) (hh_integrable : Integrable h) (hfgh_pow_le : PL_dim1_cond t f g h) :
    PL_dim1_conclusion t f g h := by sorry

#well_defined_obligations prekopa_leindler_dim1
attribute [well_defined by
    exact ⟨hf_nonneg, fun _ _ => by linarith, hg_nonneg, fun _ _ => h0t.le⟩
    exact ⟨inferInstance, hf_integrable, integral_nonneg hf_nonneg, fun _ => by linarith,
      hg_integrable, integral_nonneg hg_nonneg, fun _ => h0t.le, by linarith, fun _ => by linarith,
      h0t.le, fun _ => h0t.le, hh_integrable⟩
  ] prekopa_leindler_dim1
