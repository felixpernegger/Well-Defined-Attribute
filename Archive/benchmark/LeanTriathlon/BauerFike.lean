/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PicardGroup
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.IsDiag
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Eigenspace.Basic
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `BauerFike`

Mirrored from `LiveLeanTriathlonSorry/BauerFike/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Background

open Matrix

variable {n : ℕ}

@[well_defined for body]
def IsSubordinateMatrixNorm (norm : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop :=
  (∀ M₁ M₂ : Matrix (Fin n) (Fin n) ℂ, norm (M₁ * M₂) ≤ norm M₁ * norm M₂) ∧
  (∀ M : Matrix (Fin n) (Fin n) ℂ, ∀ γ : ℂ, Module.End.HasEigenvalue (toLin' M) γ →
    ‖γ‖ ≤ norm M) ∧
  (∀ M : Matrix (Fin n) (Fin n) ℂ, 0 ≤ norm M) ∧
  (∀ D : Matrix (Fin n) (Fin n) ℂ, D.IsDiag → norm D = ⨆ i : Fin n, ‖D i i‖) ∧
  (norm (1 : Matrix (Fin n) (Fin n) ℂ) = 1)

@[well_defined for body]
noncomputable def conditionNumber (norm : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (V : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  norm V * norm V⁻¹

end Background

section Main

open Matrix BigOperators

variable {n : ℕ}

@[AMS 47]
theorem bauer_fike
    (A : Matrix (Fin n) (Fin n) ℂ) (V Λ δA : Matrix (Fin n) (Fin n) ℂ)
    (hV : IsUnit (V.det)) (hΛ : Λ.IsDiag) (hA : A = V * Λ * V⁻¹)
    (norm : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hnorm : IsSubordinateMatrixNorm norm)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue (toLin' (A + δA)) μ) :
    ∃ i : Fin n, ‖Λ i i - μ‖ ≤ conditionNumber norm V * norm δA := by sorry

-- refactored: see `bauer_fike.refactored` (certified) and `bauer_fike.iff_refactored`.
-- junk, benign: `⨆ i : Fin n, ‖D i i‖` needs `Nonempty (Fin n)`. At `n = 0` it is `sSup ∅ = 0`, so
-- `IsSubordinateMatrixNorm` demands `norm 1 = 0 = 1` and is unsatisfiable; the statement is then
-- vacuous, as it has to be (no eigenvalues in dimension 0). The other conjuncts hold.
#well_defined_obligations bauer_fike
prove_well_defined bauer_fike


/-- `bauer_fike` without junk values: `n ≠ 0` (`[NeZero n]`), so the `⨆ i : Fin n` in
`IsSubordinateMatrixNorm` ranges over a nonempty type. Equivalent to `bauer_fike`
(`bauer_fike.iff_refactored`): at `n = 0`, `IsSubordinateMatrixNorm` is unsatisfiable. -/
theorem bauer_fike.refactored [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℂ) (V Λ δA : Matrix (Fin n) (Fin n) ℂ)
    (hV : IsUnit (V.det)) (hΛ : Λ.IsDiag) (hA : A = V * Λ * V⁻¹)
    (norm : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hnorm : IsSubordinateMatrixNorm norm)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue (toLin' (A + δA)) μ) :
    ∃ i : Fin n, ‖Λ i i - μ‖ ≤ conditionNumber norm V * norm δA := by sorry

#well_defined_obligations bauer_fike.refactored
prove_well_defined bauer_fike.refactored by
  all_goals
    wd_split
    all_goals first
      | infer_instance
      | exact Complex.normSq_nonneg _
      | exact (Set.finite_range _).bddAbove

theorem bauer_fike.iff_refactored :
    type_of% @bauer_fike ↔ type_of% @bauer_fike.refactored := by
  constructor
  · intro H n _ A V Λ δA hV hΛ hA norm hnorm μ hμ
    exact H A V Λ δA hV hΛ hA norm hnorm μ hμ
  · intro H n A V Λ δA hV hΛ hA norm hnorm μ hμ
    obtain rfl | hn := eq_or_ne n 0
    · have h1 := hnorm.2.2.2.1 1 Matrix.isDiag_one
      rw [hnorm.2.2.2.2, Real.iSup_of_isEmpty] at h1
      exact absurd h1 one_ne_zero
    · haveI : NeZero n := ⟨hn⟩
      exact H A V Λ δA hV hΛ hA norm hnorm μ hμ

end Main
