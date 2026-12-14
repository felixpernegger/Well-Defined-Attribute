module

public import Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.Set.Operations

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Floor.Defs`

The tags that can first be stated in `Mathlib.Algebra.Order.Floor.Defs` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.floor.{u_1} {α : Type u_1} [Semiring α] [PartialOrder α] [FloorSemiring α] : α → ℕ
--|   `⌊a⌋₊` is the greatest natural `n` such that `n ≤ a`. If `a` is negative, then `⌊a⌋₊ = 0`.
-- Questionable: `⌊a⌋₊ = 0` for negative `a` is documented, but no natural number is below `a`.
declare_well_defined {α : Type*} [Semiring α] [PartialOrder α] [FloorSemiring α] (a : α) :
  Nat.floor a if 0 ≤ a

/-! ## Tags of operations not declared in this module -/
