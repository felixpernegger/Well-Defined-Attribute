module

public import Mathlib.Algebra.Order.Floor.Div
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Floor.Div`

Mirror of `Mathlib.Algebra.Order.Floor.Div` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Order.Floor.Div`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Nat.instFloorDiv : FloorDiv ℕ ℕ

--| instance Nat.instCeilDiv : CeilDiv ℕ ℕ

--| instance Pi.instFloorDiv.{u_1, u_2, u_4} {ι : Type u_1} {α : Type u_2} {π : ι → Type u_4}
--|    [AddCommMonoid α] [PartialOrder α] [(i : ι) → AddCommMonoid (π i)]
--|    [(i : ι) → PartialOrder (π i)] [(i : ι) → SMulZeroClass α (π i)]
--|    [(i : ι) → FloorDiv α (π i)] : FloorDiv α ((i : ι) → π i)

--| instance Pi.instCeilDiv.{u_1, u_2, u_4} {ι : Type u_1} {α : Type u_2} {π : ι → Type u_4}
--|    [AddCommMonoid α] [PartialOrder α] [(i : ι) → AddCommMonoid (π i)]
--|    [(i : ι) → PartialOrder (π i)] [(i : ι) → SMulZeroClass α (π i)]
--|    [(i : ι) → CeilDiv α (π i)] : CeilDiv α ((i : ι) → π i)

--| instance Finsupp.instFloorDiv.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β] [PartialOrder β]
--|    [SMulZeroClass α β] [FloorDiv α β] : FloorDiv α (ι →₀ β)

--| instance Finsupp.instCeilDiv.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β] [PartialOrder β]
--|    [SMulZeroClass α β] [CeilDiv α β] : CeilDiv α (ι →₀ β)

/-! ## Tags of operations not declared in this module -/

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α β : Type*} [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β]
    [PartialOrder β] [SMulZeroClass α β] [FloorDiv α β] (b : β) (a : α) :
    FloorDiv.floorDiv b a if 0 < a

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α β : Type*} [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β]
    [PartialOrder β] [SMulZeroClass α β] [CeilDiv α β] (b : β) (a : α) :
    CeilDiv.ceilDiv b a if 0 < a
