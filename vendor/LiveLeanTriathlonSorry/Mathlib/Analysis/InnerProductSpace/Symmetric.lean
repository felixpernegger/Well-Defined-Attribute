/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

namespace LinearMap

lemma isSymmetric_iff_Hermitian {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (b : OrthonormalBasis ι 𝕜 E) (T : E →ₗ[𝕜] E) :
    T.IsSymmetric ↔ (T.toMatrixOrthonormal b).IsHermitian := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

attribute [local grind .] LinearMap.IsSymmetric.eigenvalues_antitone List.sortedGE_ofFn_iff in
lemma IsSymmetric.eigenvlaues_linearIsometryEquiv_conj {𝕜 E F: Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (hn' : Module.finrank 𝕜 F = n)
    {T : E →ₗ[𝕜] E} (hT : IsSymmetric T) (f : E ≃ₗᵢ[𝕜] F) : hT.eigenvalues hn =
    ((LinearMap.isSymmetric_linearIsometryEquiv_conj_iff T f).mpr hT).eigenvalues hn' := by
  set hT' := (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff T f).mpr hT with hT'_symm_def
  refine List.ofFn_injective <| List.Perm.eq_of_sortedGE (by grind) (by grind) ?_
  convert congr(Multiset.map RCLike.re $(hT.roots_charpoly_eq_eigenvalues hn ▸
    f.toLinearEquiv.charpoly_conj T ▸ hT'.roots_charpoly_eq_eigenvalues hn'))
  simp [Function.comp_def]

lemma IsSymmetric.toMatrix_eigenvectorBasis_diagonal {E 𝕜 : Type*} {n} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (hn : Module.finrank 𝕜 E = n)
    [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    LinearMap.toMatrix (hT.eigenvectorBasis hn).toBasis (hT.eigenvectorBasis hn).toBasis T =
    Matrix.diagonal (RCLike.ofReal ∘ (hT.eigenvalues hn)) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Matrix.diagonal, Matrix.of_apply]
  split_ifs with hij <;> simp [RCLike.real_smul_eq_coe_mul, hij]

