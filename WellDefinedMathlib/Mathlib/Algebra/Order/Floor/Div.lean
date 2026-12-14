module

public import Mathlib.Algebra.Order.Floor.Div
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Floor.Div`

The tags that can first be stated in `Mathlib.Algebra.Order.Floor.Div` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α β : Type*} [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β]
    [PartialOrder β] [SMulZeroClass α β] [FloorDiv α β] (b : β) (a : α) :
    FloorDiv.floorDiv b a if 0 < a

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α β : Type*} [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β]
    [PartialOrder β] [SMulZeroClass α β] [CeilDiv α β] (b : β) (a : α) :
    CeilDiv.ceilDiv b a if 0 < a
