module

public import Mathlib.Order.TypeTags
import all Mathlib.Order.TypeTags
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Order.TypeTags`

Mirror of `Mathlib.Order.TypeTags` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Order.TypeTags`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def WithBot.{u_2} (α : Type u_2) : Type u_2
--|   Attach `⊥` to a type.
-- total

--| def WithTop.{u_2} (α : Type u_2) : Type u_2
--|   Attach `⊤` to a type.
-- total

--| def WithBot.some.{u_1} {α : Type u_1} : α → WithBot α
--|   The canonical map from `α` into `WithBot α`
-- total

--| def WithTop.some.{u_1} {α : Type u_1} : α → WithTop α
--|   The canonical map from `α` into `WithTop α`
-- total

--| instance WithTop.coe.{u_1} {α : Type u_1} : Coe α (WithTop α)

--| instance WithBot.coe.{u_1} {α : Type u_1} : Coe α (WithBot α)

--| instance WithBot.bot.{u_1} {α : Type u_1} : Bot (WithBot α)

--| instance WithTop.top.{u_1} {α : Type u_1} : Top (WithTop α)

--| def WithBot.recBotCoe.{u_1, u_2} {α : Type u_1} {C : WithBot α → Sort u_2} (bot : C ⊥)
--|    (coe : (a : α) → C ↑a) (n : WithBot α) : C n
--|   Recursor for `WithBot` using the preferred forms `⊥` and `↑a`.
-- total

--| def WithTop.recTopCoe.{u_1, u_2} {α : Type u_1} {C : WithTop α → Sort u_2} (top : C ⊤)
--|    (coe : (a : α) → C ↑a) (n : WithTop α) : C n
--|   Recursor for `WithTop` using the preferred forms `⊤` and `↑a`.
-- total

/-! ## Tags of operations not declared in this module -/
