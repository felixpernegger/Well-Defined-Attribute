module

public import Init.Data.Order.MinMaxOn
import all Init.Data.Order.MinMaxOn
public import WellDefined
public import WellDefinedMathlib.Init.Data.Order.Ord

/-!
# Well-definedness tags for `Init.Data.Order.MinMaxOn`

Mirror of `Init.Data.Order.MinMaxOn` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Order.MinMaxOn`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def minOn.{u_1, u_2} {β : Type u_1} {α : Sort u_2} [LE β] [DecidableLE β] (f : α → β)
--|    (x y : α) : α
--|   Returns either `x` or `y`, the one with the smaller value under `f`.
--|
--|   If `f x ≤ f y`, it returns `x`, and otherwise returns `y`.
-- total

--| def maxOn.{u_1, u_2} {β : Type u_1} {α : Sort u_2} [i : LE β] [DecidableLE β] (f : α → β)
--|    (x y : α) : α
--|   Returns either `x` or `y`, the one with the greater value under `f`.
--|
--|   If `f y ≤ f x`, it returns `x`, and otherwise returns `y`.
-- total

/-! ## Tags of operations not declared in this module -/
