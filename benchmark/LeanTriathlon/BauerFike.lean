/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import LiveLeanTriathlonSorry.Util.Attributes
public import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Eigenspace.Basic
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/BauerFike.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BauerFike`

Mirrored from `LiveLeanTriathlonSorry/BauerFike/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Background

open Matrix

variable {n : ℕ}

@[well_defined if [(∀ (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ), norm (M₁ * M₂) ≤ norm M₁ * norm M₂) → ∀ (M : Matrix (Fin n) (Fin n) ℂ) (γ : ℂ), Module.End.HasEigenvalue (M := Fin n → ℂ) ((Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) M) γ → (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) γ,
    (∀ (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ), norm (M₁ * M₂) ≤ norm M₁ * norm M₂) → (∀ (M : Matrix (Fin n) (Fin n) ℂ) (γ : ℂ), Module.End.HasEigenvalue (M := Fin n → ℂ) ((Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) M) γ → ‖γ‖ ≤ norm M) → (∀ (M : Matrix (Fin n) (Fin n) ℂ), (0 : ℝ) ≤ norm M) → ∀ (D : Matrix (Fin n) (Fin n) ℂ), D.IsDiag → ∀ (i : Fin n), (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) (D i i),
    (∀ (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ), norm (M₁ * M₂) ≤ norm M₁ * norm M₂) → (∀ (M : Matrix (Fin n) (Fin n) ℂ) (γ : ℂ), Module.End.HasEigenvalue (M := Fin n → ℂ) ((Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) M) γ → ‖γ‖ ≤ norm M) → (∀ (M : Matrix (Fin n) (Fin n) ℂ), (0 : ℝ) ≤ norm M) → ∀ (D : Matrix (Fin n) (Fin n) ℂ), D.IsDiag → Nonempty (Fin n),
    (∀ (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ), norm (M₁ * M₂) ≤ norm M₁ * norm M₂) → (∀ (M : Matrix (Fin n) (Fin n) ℂ) (γ : ℂ), Module.End.HasEigenvalue (M := Fin n → ℂ) ((Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) M) γ → ‖γ‖ ≤ norm M) → (∀ (M : Matrix (Fin n) (Fin n) ℂ), (0 : ℝ) ≤ norm M) → ∀ (D : Matrix (Fin n) (Fin n) ℂ), D.IsDiag → BddAbove (α := ℝ) (Set.range fun (i : Fin n) ↦ ‖D i i‖)]
  by all_goals try wd_conds]
def IsSubordinateMatrixNorm (norm : Matrix (Fin n) (Fin n) ℂ → ℝ) : Prop :=
  (∀ M₁ M₂ : Matrix (Fin n) (Fin n) ℂ, norm (M₁ * M₂) ≤ norm M₁ * norm M₂) ∧
  (∀ M : Matrix (Fin n) (Fin n) ℂ, ∀ γ : ℂ, Module.End.HasEigenvalue (toLin' M) γ →
    ‖γ‖ ≤ norm M) ∧
  (∀ M : Matrix (Fin n) (Fin n) ℂ, 0 ≤ norm M) ∧
  (∀ D : Matrix (Fin n) (Fin n) ℂ, D.IsDiag → norm D = ⨆ i : Fin n, ‖D i i‖) ∧
  (norm (1 : Matrix (Fin n) (Fin n) ℂ) = 1)

@[well_defined if [IsUnit V.det]
  by all_goals try wd_conds]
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
attribute [well_defined] bauer_fike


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
attribute [well_defined by
  all_goals
    wd_split
    all_goals first
      | infer_instance
      | exact Complex.normSq_nonneg _
      | exact (Set.finite_range _).bddAbove
  ] bauer_fike.refactored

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
