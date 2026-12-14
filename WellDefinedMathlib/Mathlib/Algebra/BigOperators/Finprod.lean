module

public import Mathlib.Algebra.BigOperators.Finprod
import all Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Finprod`

The tags that can first be stated in `Mathlib.Algebra.BigOperators.Finprod` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def finsum.{u_6, u_7} {M : Type u_6} {α : Sort u_7} [AddCommMonoid M] (f : α → M) : M
--|   Sum of `f x` as `x` ranges over the elements of the support of `f`, if it's finite. Zero
--|   otherwise.
-- `α` is a `Sort`, so the condition is stated on `f ∘ PLift.down`, exactly as in the definition.
declare_well_defined {M : Type*} {α : Sort*} [AddCommMonoid M] (f : α → M) :
    finsum f if Function.HasFiniteSupport (f ∘ PLift.down)

--| def finprod.{u_6, u_7} {M : Type u_6} {α : Sort u_7} [CommMonoid M] (f : α → M) : M
--|   Product of `f x` as `x` ranges over the elements of the multiplicative support of `f`, if it's
--|   finite. One otherwise.
declare_well_defined {M : Type*} {α : Sort*} [CommMonoid M] (f : α → M) :
    finprod f if Function.HasFiniteMulSupport (f ∘ PLift.down)

/-! ## Tags of operations not declared in this module -/
