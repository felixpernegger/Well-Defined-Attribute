module

public import Init.Data.Array.Lex.Basic
import all Init.Data.Array.Lex.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Lemmas
public import WellDefinedMathlib.Init.Data.Range.Polymorphic.Basic

/-!
# Well-definedness tags for `Init.Data.Array.Lex.Basic`

Mirror of `Init.Data.Array.Lex.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Array.Lex.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.lex.{u_1} {α : Type u_1} [BEq α] (as bs : Array α)
--|    (lt : α → α → Bool := by exact (· < ·)) : Bool
--|   Compares arrays lexicographically with respect to a comparison `lt` on their elements.
--|
--|   Specifically, `Array.lex as bs lt` is true if
--|   * `bs` is larger than `as` and `as` is pairwise equivalent via `==` to the initial segment of
--|   `bs`, or
--|   * there is an index `i` such that `lt as[i] bs[i]`, and for all `j < i`, `as[j] == bs[j]`.
-- total

/-! ## Tags of operations not declared in this module -/
