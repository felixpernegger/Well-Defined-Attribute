/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.Pointwise
public import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.InnerRegular
public import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/PrekopaLeindler.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `PrekopaLeindler`

Mirrored from `LiveLeanTriathlonSorry/PrekopaLeindler/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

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
  -- port: the dump dropped the closed condition `CompleteSpace ℝ` of `∫`.
  by all_goals first | infer_instance | wd_conds]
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
  all_goals intros
  all_goals first
    | infer_instance
    | exact ‹0 ≤ f› _
    | exact ‹0 ≤ g› _
    | exact ‹0 ≤ h› _
    | exact integral_nonneg ‹0 ≤ f›
    | exact integral_nonneg ‹0 ≤ g›
    | exact integral_nonneg ‹0 ≤ h›
  ] prekopa_leindler_dim1
