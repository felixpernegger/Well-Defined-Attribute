module

public import Init.Data.List.ControlImpl
import all Init.Data.List.ControlImpl
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Impl

/-!
# Well-definedness tags for `Init.Data.List.ControlImpl`

Mirror of `Init.Data.List.ControlImpl` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.List.ControlImpl`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.flatMapMTR.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
--|    (f : α → m (List β)) (as : List α) : m (List β)
--|   Applies a monadic function that returns a list to each element of a list, from left to right,
--|   and concatenates the resulting lists.
-- skip: monadic

--| def List.flatMapMTR.loop.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w}
--|    {β : Type u} (f : α → m (List β)) : List α → List (List β) → m (List β)
-- skip: monadic

/-! ## Tags of operations not declared in this module -/
