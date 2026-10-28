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
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `PrekopaLeindler`

Mirrored from `LiveLeanTriathlonSorry/PrekopaLeindler/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

open ENNReal MeasureTheory Pointwise Real Set Filter MeasurableSet

@[well_defined for body]
abbrev PL_dim1_cond (t : ℝ) (f g h : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  (x y : EuclideanSpace ℝ (Fin 1)) → (f x) ^ (1 - t) * (g y) ^ t ≤ h (x + y)

@[well_defined for body]
abbrev PL_dim1_conclusion (t : ℝ) (f g h : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  (∫ x, f x) ^ (1 - t) * (∫ y, g y) ^ t ≤ (1 - t) ^ (1 - t) * t ^ t * (∫ x, h x)

@[AMS 28]
lemma prekopa_leindler_dim1
    {t : ℝ} (h0t : 0 < t) (ht1 : t < 1) {f g h : EuclideanSpace ℝ (Fin 1) → ℝ} (hf_nonneg : 0 ≤ f)
    (hf_integrable : Integrable f) (hg_nonneg : 0 ≤ g) (hg_integrable : Integrable g)
    (hh_nonneg : 0 ≤ h) (hh_integrable : Integrable h) (hfgh_pow_le : PL_dim1_cond t f g h) :
    PL_dim1_conclusion t f g h := by sorry

#well_defined_obligations prekopa_leindler_dim1
prove_well_defined prekopa_leindler_dim1 by
  · wd_unfold
    exact ⟨hf_nonneg, fun _ _ => by linarith, hg_nonneg, fun _ _ => h0t.le⟩
  · wd_unfold
    exact ⟨inferInstance, hf_integrable, integral_nonneg hf_nonneg, fun _ => by linarith,
      hg_integrable, integral_nonneg hg_nonneg, fun _ => h0t.le, by linarith, fun _ => by linarith,
      h0t.le, fun _ => h0t.le, hh_integrable⟩
