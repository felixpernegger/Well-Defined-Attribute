module

public import Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Exponent`

The tags that can first be stated in `Mathlib.GroupTheory.Exponent` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Monoid.exponent.{u} (G : Type u) [Monoid G] : ℕ
--|   The exponent of a group is the smallest positive integer `n` such that `g ^ n = 1` for all `g
--|   ∈ G` if it exists, otherwise it is zero by convention.
-- Questionable: `0` if no exponent exists is documented as a convention (as `orderOf`).
declare_well_defined (G : Type*) [Monoid G] : Monoid.exponent G if Monoid.ExponentExists G

--| def AddMonoid.exponent.{u} (G : Type u) [AddMonoid G] : ℕ
--|   The exponent of an additive group is the smallest positive integer `n` such that `n • g = 0`
--|   for all `g ∈ G` if it exists, otherwise it is zero by convention.
-- Questionable: `0` if no exponent exists is documented as a convention (as
-- `addOrderOf`).
declare_well_defined (G : Type*) [AddMonoid G] :
  AddMonoid.exponent G if AddMonoid.ExponentExists G

/-! ## Tags of operations not declared in this module -/
