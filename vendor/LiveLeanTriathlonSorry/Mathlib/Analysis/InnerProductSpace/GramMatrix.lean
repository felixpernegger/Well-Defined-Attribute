/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Real.Hom

@[expose] public section

namespace Matrix

lemma gram_not_PosDef_det {E I : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : I → E)
    (h : ¬ (gram ℝ v).PosDef) :
    (gram ℝ v).det = 0 := by_contra fun h1 ↦ h <| (posSemidef_gram ℝ _).posDef_iff_isUnit.2 <|
  (gram ℝ v).isUnit_iff_isUnit_det.2 <| Ne.isUnit h1

lemma submatrix_gram' {E n 𝕜 m : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (v : n → E) (f : m → n) :
    (Matrix.gram 𝕜 v).submatrix f f = Matrix.gram 𝕜 (v ∘ f) := by rfl

lemma det_gram_eq_prod_infDist {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [LinearOrder I] (v : I → E) : (Matrix.gram ℝ v).det =
    ∏ i, (Metric.infDist (v i) (Submodule.span ℝ (v '' Set.Ioi i)))^2 := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

theorem gram_eq_conj_mul {E : Type*} {n m} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin m → E) {o : Module.Basis (Fin n) ℝ E}
    (ho : Orthonormal ℝ o) : gram ℝ b = (o.toMatrix b)ᵀ * (o.toMatrix b) := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry
