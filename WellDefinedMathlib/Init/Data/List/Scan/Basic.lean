module

public import Init.Data.List.Scan.Basic
import all Init.Data.List.Scan.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Basic

/-!
# Well-definedness tags for `Init.Data.List.Scan.Basic`

Mirror of `Init.Data.List.Scan.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.List.Scan.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.scanlM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {β : Type u_1} {α : Type u_3}
--|    [Monad m] (f : β → α → m β) (init : β) (l : List α) : m (List β)
--|   Folds a monadic function over a list from the left, accumulating partial results starting with
--|   `init`. The accumulated values are combined with the each element of the list in order, using
--|   `f`.
-- skip: monadic

--| def List.scanrM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    [Monad m] (f : α → β → m β) (init : β) (xs : List α) : m (List β)
--|   Folds a monadic function over a list from the right, accumulating partial results starting
--|   with `init`. The accumulated values are combined with the each element of the list in order,
--|   using `f`.
-- skip: monadic

--| def List.scanl.{u_1, u_2} {β : Type u_1} {α : Type u_2} (f : β → α → β) (init : β)
--|    (as : List α) : List β
--|   Fold a function `f` over the list from the left, returning the list of partial results.
--|   ```
--|   scanl (+) 0 [1, 2, 3] = [0, 1, 3, 6]
--|   ```
-- total

--| def List.scanr.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β → β) (init : β)
--|    (as : List α) : List β
--|   Fold a function `f` over the list from the right, returning the list of partial results.
--|   ```
--|   scanr (+) 0 [1, 2, 3] = [6, 5, 3, 0]
--|   ```
-- total

/-! ## Tags of operations not declared in this module -/
