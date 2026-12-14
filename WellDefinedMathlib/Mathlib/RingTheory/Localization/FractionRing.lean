module

public import Mathlib.RingTheory.Localization.FractionRing
import all Mathlib.RingTheory.Localization.FractionRing
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.Localization.FractionRing`

The tags that can first be stated in `Mathlib.RingTheory.Localization.FractionRing` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def IsFractionRing.inv.{u_6, u_7} (A : Type u_6) [CommRing A] {K : Type u_7} [CommRing K]
--|    [Algebra A K] [IsFractionRing A K] [IsDomain A] (z : K) : K
--|   The inverse of an element in the field of fractions of an integral domain.
-- The field inverse built for `toField`: undocumented junk `inv 0 = 0` (as `x⁻¹`).
declare_well_defined (A : Type*) [CommRing A] {K : Type*} [CommRing K] [Algebra A K]
    [IsFractionRing A K] [IsDomain A] (z : K) :
  IsFractionRing.inv A z if z ≠ 0

/-! ## Tags of operations not declared in this module -/
