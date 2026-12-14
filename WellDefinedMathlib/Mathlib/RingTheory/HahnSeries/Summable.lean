module

public import Mathlib.RingTheory.HahnSeries.Summable
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.HahnSeries.Summable`

The tags that can first be stated in `Mathlib.RingTheory.HahnSeries.Summable` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def HahnSeries.SummableFamily.powers.{u_1, u_3} {Γ : Type u_1} {R : Type u_3}
--|    [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]
--|    (x : HahnSeries Γ R) : HahnSeries.SummableFamily Γ R ℕ
--|   A summable family of powers of a Hahn series `x`. If `x` has non-positive `orderTop`, then
--|   return a junk value given by pretending `x = 0`.
declare_well_defined {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] (x : HahnSeries Γ R) :
    HahnSeries.SummableFamily.powers x if 0 < x.orderTop

/-! ## Tags of operations not declared in this module -/
