module

public import Mathlib.Algebra.Homology.EulerCharacteristic
import all Mathlib.Algebra.Homology.EulerCharacteristic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Category.ModuleCat.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Homology.HomologicalComplex
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Well-definedness tags for `Mathlib.Algebra.Homology.EulerCharacteristic`

Mirror of `Mathlib.Algebra.Homology.EulerCharacteristic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.Homology.EulerCharacteristic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev ComplexShape.χ.{u_1} {ι : Type u_1} (c : ComplexShape ι) [c.EulerCharSigns] : ι → ℤˣ
--|   The sign at index `i` for Euler characteristic computations.
-- total

--| instance ComplexShape.eulerCharSignsUpInt : (ComplexShape.up ℤ).EulerCharSigns

--| instance ComplexShape.eulerCharSignsDownInt : (ComplexShape.down ℤ).EulerCharSigns

--| instance ComplexShape.eulerCharSignsUpNat : (ComplexShape.up ℕ).EulerCharSigns

--| instance ComplexShape.eulerCharSignsDownNat : (ComplexShape.down ℕ).EulerCharSigns

--| def GradedObject.finrankSupport.{u_1, u_2, u_3} {R : Type u_1} [Ring R] {ι : Type u_2}
--|    (X : CategoryTheory.GradedObject ι (ModuleCat R)) : Set ι
--|   The support of a graded object with respect to finite rank: the set of indices where the rank
--|   is nonzero.
-- Questionable: the docstring says "indices where the rank is nonzero", but
-- infinite-rank indices are left out (junk `finrank = 0`).
declare_well_defined {R : Type*} [Ring R] {ι : Type*}
    (X : CategoryTheory.GradedObject ι (ModuleCat R)) :
    GradedObject.finrankSupport X if ∀ i, Module.rank R (X i) < Cardinal.aleph0 by
  · exact h_wd i

--| def GradedObject.eulerChar.{u_1, u_2, u_3} {R : Type u_1} [Ring R] {ι : Type u_2}
--|    (c : ComplexShape ι) [c.EulerCharSigns]
--|    (X : CategoryTheory.GradedObject ι (ModuleCat R)) : ℤ
--|   The Euler characteristic of a graded object as a sum over all indices. The sign at each index
--|   is determined by the `ComplexShape.EulerCharSigns` instance. Defaults to 0 if the support of
--|   the ranks of the objects of `X` is infinite.
declare_well_defined {R : Type*} [Ring R] {ι : Type*} (c : ComplexShape ι)
    [c.EulerCharSigns]
    (X : CategoryTheory.GradedObject ι (ModuleCat R)) :
    GradedObject.eulerChar c X if [∀ i, Module.rank R (X i) < Cardinal.aleph0,
      (GradedObject.finrankSupport X).Finite] by
  · exact h_wd_1
  · exact h_wd_1 _
  · exact h_wd_1 _
  · have hs : Function.support (fun i => (c.χ i : ℤ) * Module.finrank R (X i)) =
        GradedObject.finrankSupport X := by
      simp only [GradedObject.finrankSupport,
        Function.support_mul_of_ne_zero_left (fun i => Units.ne_zero (c.χ i))]
      ext i; simp [Function.mem_support]
    show (Function.support _).Finite
    rw [Function.support_comp_eq_preimage, hs]
    exact h_wd_2.preimage PLift.down_injective.injOn

--| abbrev HomologicalComplex.eulerChar.{u_1, u_2, u_3} {R : Type u_1} [Ring R] {ι : Type u_2}
--|    {c : ComplexShape ι} [c.EulerCharSigns] (C : HomologicalComplex (ModuleCat R) c) : ℤ
--|   The Euler characteristic of a homological complex as a sum over all indices using `finsum`.
--|   The sign at each index is determined by the `ComplexShape.EulerCharSigns` instance. Defaults
--|   to 0 if the support of the ranks is infinite.
declare_well_defined {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    [c.EulerCharSigns]
    (C : HomologicalComplex (ModuleCat R) c) :
    C.eulerChar if [∀ i, Module.rank R (C.X i) < Cardinal.aleph0,
      (GradedObject.finrankSupport C.X).Finite] by
  · exact h_wd_1
  · exact h_wd_1

--| abbrev HomologicalComplex.homologyEulerChar.{u_1, u_2, u_3} {R : Type u_1} [Ring R]
--|    {ι : Type u_2} {c : ComplexShape ι} [c.EulerCharSigns]
--|    (C : HomologicalComplex (ModuleCat R) c) [∀ (i : ι), C.HasHomology i] : ℤ
--|   The homological Euler characteristic as a sum over all indices using `finsum`. This is the
--|   Euler characteristic computed from the homology groups rather than the original complex.
--|   Defaults to 0 if the support of the ranks is infinite.
declare_well_defined {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    [c.EulerCharSigns]
    (C : HomologicalComplex (ModuleCat R) c) [∀ i : ι, C.HasHomology i] :
    C.homologyEulerChar if [∀ i, Module.rank R (C.homology i) < Cardinal.aleph0,
      (GradedObject.finrankSupport (fun i => C.homology i)).Finite] by
  · exact h_wd_1
  · exact h_wd_1

/-! ## Tags of operations not declared in this module -/
