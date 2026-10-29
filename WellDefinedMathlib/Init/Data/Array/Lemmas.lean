module

public import Init.Data.Array.Lemmas
import all Init.Data.Array.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.DecidableEq
public import WellDefinedMathlib.Init.Data.Fin.Lemmas
public import WellDefinedMathlib.Init.Data.Function
public import WellDefinedMathlib.Init.Data.List.Impl
public import WellDefinedMathlib.Init.Data.List.Monadic

/-!
# Well-definedness tags for `Init.Data.Array.Lemmas`

Mirror of `Init.Data.Array.Lemmas` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Array.Lemmas`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.toListRev.{u_1} {α : Type u_1} (xs : Array α) : List α
--|   Converts an array to a list that contains the same elements in the opposite order.
--|
--|   This is equivalent to, but more efficient than, `Array.toList ∘ List.reverse`.
--|
--|   Examples:
--|   * `#[1, 2, 3].toListRev = [3, 2, 1]`
--|   * `#["blue", "yellow"].toListRev = ["yellow", "blue"]`
-- total

/-! ## Tags of operations not declared in this module -/
