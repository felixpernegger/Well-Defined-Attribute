module

public import Init.GetElem
public import WellDefined
public import WellDefinedMathlib.Init.Data.Option.Basic
public import WellDefinedMathlib.Init.Util

/-!
# Well-definedness tags for `Init.GetElem`

Mirror of `Init.GetElem` (see `scripts/mirror.py`). The imports and the `--|` lines (a checklist
of the declarations of `Init.GetElem`) are generated; everything else is edited by hand. A tag goes
below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def outOfBounds.{u_1} {α : Sort u_1} [Inhabited α] : α
-- Always junk: panics with the value `default`.
declare_well_defined {α : Sort _} [Inhabited α] : (outOfBounds : α) if False

--| abbrev decidableGetElem?.{u_1, u_2, u_3} {coll : Type u_1} {idx : Type u_2} {elem : Type u_3}
--|    {valid : coll → idx → Prop} [GetElem coll idx elem valid] (xs : coll) (i : idx)
--|    [Decidable (valid xs i)] : Option elem
--|   Helper function for implementation of `GetElem?.getElem?`.
-- total

--| instance instGetElem?OfGetElemOfDecidable.{u_1, u_2, u_3} {coll : Type u_1} {idx : Type u_2}
--|    {elem : Type u_3} {valid : coll → idx → Prop} [GetElem coll idx elem valid]
--|    [(xs : coll) → (i : idx) → Decidable (valid xs i)] : GetElem? coll idx elem valid

--| instance Fin.instGetElemFinVal.{u_1, u_2} {cont : Type u_1} {elem : Type u_2}
--|    {dom : cont → Nat → Prop} {n : Nat} [GetElem cont Nat elem dom] :
--|    GetElem cont (Fin n) elem fun xs i ↦ dom xs ↑i

--| instance Fin.instGetElem?FinVal.{u_1, u_2} {cont : Type u_1} {elem : Type u_2}
--|    {dom : cont → Nat → Prop} {n : Nat} [GetElem? cont Nat elem dom] :
--|    GetElem? cont (Fin n) elem fun xs i ↦ dom xs ↑i

--| instance List.instGetElemNatLtLength.{u_1} {α : Type u_1} :
--|    GetElem (List α) Nat α fun as i ↦ i < as.length

--| def List.get?Internal.{u_1} {α : Type u_1} (as : List α) (i : Nat) : Option α
--|   Internal implementation of `as[i]?`. Do not use directly.
-- total

--| def List.get!Internal.{u_1} {α : Type u_1} [Inhabited α] (as : List α) (i : Nat) : α
--|   Internal implementation of `as[i]!`. Do not use directly.
-- What `as[i]!` unfolds to; panics (value `default`) out of bounds.
declare_well_defined {α : Type _} [Inhabited α] (as : List α) (i : Nat) :
    as.get!Internal i if i < as.length by
  -- The fallthrough arm: the other arms did not match.
  cases as <;> cases i <;> subst_vars <;> simp_all

--| instance List.instGetElem?NatLtLength.{u_1} {α : Type u_1} :
--|    GetElem? (List α) Nat α fun as i ↦ i < as.length

--| instance Array.instGetElemNatLtSize.{u_1} {α : Type u_1} :
--|    GetElem (Array α) Nat α fun xs i ↦ i < xs.size

--| instance Array.instGetElem?NatLtSize.{u_1} {α : Type u_1} :
--|    GetElem? (Array α) Nat α fun xs i ↦ i < xs.size

/-! ## Tags of operations not declared in this module -/

-- `xs[i]!` for every collection: panics with the value `default` unless the index is valid.
-- trusted: no value (an operation of a class)
declare_well_defined trusted {coll : Type _} {idx : Type _} {elem : Type _}
    {valid : coll → idx → Prop} [GetElem? coll idx elem valid] [Inhabited elem] (xs : coll)
    (i : idx) : xs[i]! if valid xs i
