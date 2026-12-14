module

public import Mathlib.Algebra.Order.Archimedean.Class
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Archimedean.Class`

The tags that can first be stated in `Mathlib.Algebra.Order.Archimedean.Class` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MulArchimedeanClass.subgroup.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (s : UpperSet (MulArchimedeanClass M)) : Subgroup M
--|   Make `MulArchimedeanClass.subsemigroup` a subgroup by assigning s = ⊤ with a junk value ⊥.
declare_well_defined {M : Type*} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    (s : UpperSet (MulArchimedeanClass M)) :
    MulArchimedeanClass.subgroup s if s ≠ ⊤

--| def ArchimedeanClass.addSubgroup.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (s : UpperSet (ArchimedeanClass M)) : AddSubgroup M
--|   Make `ArchimedeanClass.subsemigroup` a subgroup by assigning s = ⊤ with a junk value ⊥.
declare_well_defined {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    (s : UpperSet (ArchimedeanClass M)) :
    ArchimedeanClass.addSubgroup s if s ≠ ⊤

--| abbrev MulArchimedeanClass.ballSubgroup.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (c : MulArchimedeanClass M) : Subgroup M
--|   An open ball defined by `MulArchimedeanClass.subgroup` of `UpperSet.Ioi c`. For `c = ⊤`, we
--|   assign the junk value `⊥`.
-- `ballSubgroup` is an `abbrev` for `subgroup (UpperSet.Ioi c)`.
declare_well_defined {M : Type*} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    (c : MulArchimedeanClass M) :
    MulArchimedeanClass.ballSubgroup c if c ≠ ⊤ by
  · intro h
    apply h_wd
    by_contra hc
    have : (⊤ : MulArchimedeanClass M) ∈ (UpperSet.Ioi c : Set _) := lt_top_iff_ne_top.2 hc
    rw [h, UpperSet.coe_top] at this
    exact this

--| abbrev ArchimedeanClass.ballAddSubgroup.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (c : ArchimedeanClass M) : AddSubgroup M
--|   An open ball defined by `ArchimedeanClass.addSubgroup` of `UpperSet.Ioi c`. For `c = ⊤`, we
--|   assign the junk value `⊥`.
-- `ballAddSubgroup` is an `abbrev` for `addSubgroup (UpperSet.Ioi c)`.
declare_well_defined {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    (c : ArchimedeanClass M) :
    ArchimedeanClass.ballAddSubgroup c if c ≠ ⊤ by
  · intro h
    apply h_wd
    by_contra hc
    have : (⊤ : ArchimedeanClass M) ∈ (UpperSet.Ioi c : Set _) := lt_top_iff_ne_top.2 hc
    rw [h, UpperSet.coe_top] at this
    exact this

/-! ## Tags of operations not declared in this module -/
