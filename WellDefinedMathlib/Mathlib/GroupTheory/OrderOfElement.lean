module

public import Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.Index
public import WellDefinedMathlib.Mathlib.NumberTheory.Divisors

/-!
# Well-definedness tags for `Mathlib.GroupTheory.OrderOfElement`

The tags that can first be stated in `Mathlib.GroupTheory.OrderOfElement` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def orderOf.{u_1} {G : Type u_1} [Monoid G] (x : G) : ℕ
--|   `orderOf x` is the order of the element `x`, i.e. the `n ≥ 1`, s.t. `x ^ n = 1` if it exists.
--|   Otherwise, i.e. if `x` is of infinite order, then `orderOf x` is `0` by convention.
-- Questionable: `orderOf x = 0` for infinite order is documented as a convention.
declare_well_defined {G : Type*} [Monoid G] (x : G) : orderOf x if IsOfFinOrder x by
  · exact h_wd

--| def addOrderOf.{u_1} {G : Type u_1} [AddMonoid G] (x : G) : ℕ
--|   `addOrderOf a` is the order of the element `a`, i.e. the `n ≥ 1`, s.t. `n • a = 0` if it
--|   exists. Otherwise, i.e. if `a` is of infinite order, then `addOrderOf a` is `0` by convention.
-- Questionable: `addOrderOf x = 0` for infinite order is documented as a convention.
declare_well_defined {G : Type*} [AddMonoid G] (x : G) : addOrderOf x if IsOfFinAddOrder x by
  · exact h_wd

/-! ## Tags of operations not declared in this module -/
