module

public import Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Multiset.MapFold
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Multiset.Count
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Data.Multiset.MapFold`

Mirror of `Mathlib.Data.Multiset.MapFold` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Multiset.MapFold`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Multiset.map.{v, u_1} {α : Type u_1} {β : Type v} (f : α → β) (s : Multiset α) :
--|    Multiset β
--|   `map f s` is the lift of the list `map` operation. The multiplicity of `b` in `map f s` is the
--|   number of `a ∈ s` (counting multiplicity) such that `f a = b`.
-- total

--| def Multiset.foldl.{v, u_1} {α : Type u_1} {β : Type v} (f : β → α → β)
--|    [RightCommutative f] (b : β) (s : Multiset α) : β
--|   `foldl f H b s` is the lift of the list operation `foldl f b l`, which folds `f` over the
--|   multiset. It is well defined when `f` is right-commutative, that is, `f (f b a₁) a₂ = f (f b
--|   a₂) a₁`.
-- total

--| def Multiset.foldr.{v, u_1} {α : Type u_1} {β : Type v} (f : α → β → β)
--|    [LeftCommutative f] (b : β) (s : Multiset α) : β
--|   `foldr f H b s` is the lift of the list operation `foldr f b l`, which folds `f` over the
--|   multiset. It is well defined when `f` is left-commutative, that is, `f a₁ (f a₂ b) = f a₂ (f
--|   a₁ b)`.
-- total

/-! ## Tags of operations not declared in this module -/
