/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Janos Wolosz
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import LiveLeanTriathlonSorry.Mathlib.Algebra.Lie.HumphreysLemma

@[expose] public section

-- WellDefined: the Lie ring of an associative ring is a local instance now, as in
-- `Mathlib.Algebra.Lie.CartanCriterion` (Mathlib v4.35.0-rc2).
attribute [local instance 100] LieRing.ofAssociativeRing

@[expose] public section

open scoped TensorProduct
open LinearMap

lemma Module.End.baseChangeHom_injective
    (K : Type*) [Field K]
    (Kbar : Type*) [Field Kbar] [Algebra K Kbar]
    (V : Type*) [AddCommGroup V] [Module K V] :
    Function.Injective (Module.End.baseChangeHom K Kbar V) := by
  intro f g hfg
  ext v

  have h : (1 : Kbar) ⊗ₜ[K] f v = (1 : Kbar) ⊗ₜ[K] g v := by
    have := LinearMap.congr_fun hfg ((1 : Kbar) ⊗ₜ[K] v)
    change (f.baseChange Kbar) (1 ⊗ₜ v) = (g.baseChange Kbar) (1 ⊗ₜ v) at this
    simp only [LinearMap.baseChange_tmul] at this
    exact this

  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := Kbar) V h

section BaseChangeLemmas

variable {K : Type*} [Field K] {Kbar : Type*} [Field Kbar] [Algebra K Kbar]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma isBaseChange_end_equiv_tmul_one (f : Module.End K V) :
    ((TensorProduct.isBaseChange K V Kbar).end).equiv (1 ⊗ₜ f) = f.baseChange Kbar := by
  rw [IsBaseChange.equiv_tmul, one_smul]
  apply (TensorProduct.isBaseChange K V Kbar).algHom_ext
  intro v
  rw [IsBaseChange.endHom_comp_apply]
  change (1 : Kbar) ⊗ₜ[K] f v = f.baseChange Kbar ((1 : Kbar) ⊗ₜ[K] v)
  simp [baseChange_tmul]

private lemma ker_baseChange_eq {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    [Module K N] [Module K P] (f : N →ₗ[K] P) :
    LinearMap.ker (f.baseChange Kbar) =
      (LinearMap.ker f).baseChange (Kbar) := by
  change LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor Kbar Kbar f) = _
  rw [Module.Flat.ker_lTensor_eq]
  rfl

private lemma piRight_baseChange_component {N : Type*} [AddCommGroup N] [Module K N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    (Φ : N →ₗ[K] (ι → Q)) (w : Kbar ⊗[K] N) (i : ι) :
    TensorProduct.piRight K Kbar Kbar (fun _ : ι => Q) (Φ.baseChange Kbar w) i =
      ((LinearMap.proj i).comp Φ).baseChange Kbar w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a n => simp [LinearMap.baseChange_tmul, TensorProduct.piRight]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private lemma baseChange_pi_eq_zero {N : Type*} [AddCommGroup N] [Module K N]
    {ι : Type*} [Finite ι]
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    (Φ : N →ₗ[K] (ι → Q)) (w : Kbar ⊗[K] N)
    (h : ∀ i, ((LinearMap.proj i).comp Φ).baseChange Kbar w = 0) :
    Φ.baseChange Kbar w = 0 := by
  have := Fintype.ofFinite ι
  classical
  let e := TensorProduct.piRight K Kbar Kbar (fun _ : ι => Q)
  suffices e (Φ.baseChange Kbar w) = 0 from
    e.injective.eq_iff.mp (this.trans e.map_zero.symm)
  ext i
  rw [piRight_baseChange_component, h i, Pi.zero_apply]

end BaseChangeLemmas

theorem humphreys_lemma
    {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A B : Submodule K (Module.End K V))
    (hAB : A ≤ B)
    (x : Module.End K V)
    (hxM : x ∈ HumphreysLemma.M A B)
    (htr : ∀ z ∈ HumphreysLemma.M A B, trace K V (x * z) = 0) :
    IsNilpotent x := by
  -- WellDefined: proof broken by the Mathlib bump (v4.35.0-rc2), sorried.
  sorry
