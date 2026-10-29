module

public import Init.Data.List.Monadic
import all Init.Data.List.Monadic
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Attach

/-!
# Well-definedness tags for `Init.Data.List.Monadic`

Mirror of `Init.Data.List.Monadic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.Monadic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.mapM'.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    [Monad m] (f : α → m β) : List α → m (List β)
--|   Applies the monadic action `f` on every element in the list, left-to-right, and returns the
--|   list of results.
--|
--|   This is a non-tail-recursive variant of `List.mapM` that's easier to reason about. It cannot
--|   be used as the main definition and replaced by the tail-recursive version because they can
--|   only be proved equal when `m` is a `LawfulMonad`.
-- skip: monadic

--| def List.zipWithM'.{u, v, w, x} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type x}
--|    {γ : Type u} (f : α → β → m γ) (xs : List α) (ys : List β) : m (List γ)
--|   Applies the monadic action `f` to the corresponding elements of two lists, left-to-right,
--|   stopping at the end of the shorter list. `zipWithM' f as bs` is equivalent to `mapM id
--|   (zipWith f as bs)` for lawful `Monad` instances.
-- skip: monadic

/-! ## Tags of operations not declared in this module -/
