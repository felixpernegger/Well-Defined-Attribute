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
import WellDefinedBenchmark

/-! # LeanTriathlon: `BauerFike`

Mirrored from `LiveLeanTriathlonSorry/BauerFike/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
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

-- junk, benign: `⨆ i : Fin n, ‖D i i‖` needs `Nonempty (Fin n)`. At `n = 0` it is `sSup ∅ = 0`, so
-- `IsSubordinateMatrixNorm` demands `norm 1 = 0 = 1` and is unsatisfiable; the statement is then
-- vacuous, as it has to be (no eigenvalues in dimension 0). The other conjuncts hold.
#well_defined_obligations bauer_fike
prove_well_defined bauer_fike

end Main
