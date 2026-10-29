module

public import Mathlib.Order.Lex
import all Mathlib.Order.Lex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs

/-!
# Well-definedness tags for `Mathlib.Order.Lex`

Mirror of `Mathlib.Order.Lex` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Order.Lex`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Lex.{u_2} (α : Type u_2) : Type u_2
--|   A type synonym to equip a type with its lexicographic order.
-- total

--| def toLex.{u_1} {α : Type u_1} : α ≃ Lex α
--|   `toLex` is the identity function to the `Lex` of a type.
-- total

--| def ofLex.{u_1} {α : Type u_1} : Lex α ≃ α
--|   `ofLex` is the identity function from the `Lex` of a type.
-- total

--| instance instBEqLex.{u_2} (α : Type u_2) [BEq α] : BEq (Lex α)

--| instance instUniqueLex.{u_2} (α : Type u_2) [Unique α] : Unique (Lex α)

--| instance instCoeFunLex.{u_2, u_3} {α : Type u_2} {γ : α → Sort u_3} [H : CoeFun α γ] :
--|    CoeFun (Lex α) γ

--| def Lex.rec.{u_1, u_2} {α : Type u_1} {β : Lex α → Sort u_2} (h : (a : α) → β (toLex a))
--|    (a : Lex α) : β a
--|   A recursor for `Lex`. Use as `induction x`.
-- total

--| def Colex.{u_2} (α : Type u_2) : Type u_2
--|   A type synonym to equip a type with its lexicographic order.
-- total

--| def toColex.{u_1} {α : Type u_1} : α ≃ Colex α
--|   `toColex` is the identity function to the `Colex` of a type.
-- total

--| def ofColex.{u_1} {α : Type u_1} : Colex α ≃ α
--|   `ofColex` is the identity function from the `Colex` of a type.
-- total

--| instance instBEqColex.{u_2} (α : Type u_2) [BEq α] : BEq (Colex α)

--| instance instUniqueColex.{u_2} (α : Type u_2) [Unique α] : Unique (Colex α)

--| instance instCoeFunColex.{u_2, u_3} {α : Type u_2} {γ : α → Sort u_3} [H : CoeFun α γ] :
--|    CoeFun (Colex α) γ

--| def Colex.rec.{u_1, u_2} {α : Type u_1} {β : Colex α → Sort u_2}
--|    (h : (a : α) → β (toColex a)) (a : Colex α) : β a
--|   A recursor for `Colex`. Use as `induction x`.
-- total

/-! ## Tags of operations not declared in this module -/
