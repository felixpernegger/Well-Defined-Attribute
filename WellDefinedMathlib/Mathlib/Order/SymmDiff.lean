module

public import Mathlib.Order.SymmDiff
import all Mathlib.Order.SymmDiff
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Order.SymmDiff`

Mirror of `Mathlib.Order.SymmDiff` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Order.SymmDiff`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def symmDiff.{u_2} {α : Type u_2} [Max α] [SDiff α] (a b : α) : α
--|   The symmetric difference operator on a type with `⊔` and `\` is `(A \ B) ⊔ (B \ A)`.
-- total

--| def bihimp.{u_2} {α : Type u_2} [Min α] [HImp α] (a b : α) : α
--|   The Heyting bi-implication is `(b ⇨ a) ⊓ (a ⇨ b)`. This generalizes equivalence of
--|   propositions.
-- total

/-! ## Tags of operations not declared in this module -/
