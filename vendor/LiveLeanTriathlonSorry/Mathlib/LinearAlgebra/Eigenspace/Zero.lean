/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

open Polynomial in
lemma LinearMap.charpoly_roots_eq_minpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : Module.End K V) (x : K) :
    x ∈ u.charpoly.roots ↔ x ∈ (minpoly K u).roots := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry

open Polynomial Matrix LinearMap Module.Free

private lemma Matrix.charpoly_sub_scalar' {R : Type*} [CommRing R] {n : Type*}
    [DecidableEq n] [Fintype n] (A : Matrix n n R) (μ : R) :
    (A - scalar n μ).charpoly = A.charpoly.comp (X + C μ) := by
  simp_rw [Matrix.charpoly, det_apply, Polynomial.sum_comp]
  congr! 1 with σ
  rw [show (Equiv.Perm.sign σ • ∏ i, A.charmatrix (σ i) i).comp (X + C μ) =
      Equiv.Perm.sign σ • (∏ i, A.charmatrix (σ i) i).comp (X + C μ) by
      apply Polynomial.smul_comp]
  congr 1
  simp_rw [Polynomial.prod_comp]
  congr! with i _
  by_cases hi : σ i = i <;> simp [hi, charmatrix_apply_eq, charmatrix_apply_ne]
  ring

private lemma LinearMap.charpoly_sub_smul' {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (f : M →ₗ[R] M) (μ : R) :
    (f - μ • 1).charpoly = f.charpoly.comp (X + C μ) := by
  simp only [charpoly_def]
  have h : toMatrix (chooseBasis R M) (chooseBasis R M) (f - μ • 1) =
           toMatrix (chooseBasis R M) (chooseBasis R M) f - scalar _ μ := by
    ext i j
    simp only [map_sub, toMatrix_one, map_smul]
    by_cases hij : i = j <;> simp [hij, scalar, diagonal]
  rw [h]
  exact Matrix.charpoly_sub_scalar' _ _

