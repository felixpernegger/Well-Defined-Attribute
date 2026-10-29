module

public import Mathlib.Basic.IsEmpty.Defs
import all Mathlib.Basic.IsEmpty.Defs
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Basic.IsEmpty.Defs`

Mirror of `Mathlib.Basic.IsEmpty.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Basic.IsEmpty.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def isEmptyElim.{u, v} {α : Sort u} [IsEmpty α] {p : α → Sort v} (a : α) : p a
--|   Eliminate out of a type that `IsEmpty` (without using projection notation).
-- total

--| def IsEmpty.elim.{u, v} {α : Sort u} : IsEmpty α → {p : α → Sort v} → (a : α) → p a
--|   Eliminate out of a type that `IsEmpty` (using projection notation).
-- total

--| def IsEmpty.elim'.{u, v} {α : Sort u} {β : Sort v} (h : IsEmpty α) (a : α) : β
--|   Non-dependent version of `IsEmpty.elim`. Helpful if the elaborator cannot elaborate `h.elim a`
--|   correctly.
-- total

/-! ## Tags of operations not declared in this module -/
