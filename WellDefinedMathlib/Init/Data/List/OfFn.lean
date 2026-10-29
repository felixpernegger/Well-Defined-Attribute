module

public import Init.Data.List.OfFn
import all Init.Data.List.OfFn
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Fold
public import WellDefinedMathlib.Init.Data.List.Lemmas

/-!
# Well-definedness tags for `Init.Data.List.OfFn`

Mirror of `Init.Data.List.OfFn` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.OfFn`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.ofFn.{u_1} {α : Type u_1} {n : Nat} (f : Fin n → α) : List α
--|   Creates a list by applying `f` to each potential index in order, starting at `0`.
--|
--|   Examples:
--|   * `List.ofFn (n := 3) toString = ["0", "1", "2"]`
--|   * `List.ofFn (fun i => #["red", "green", "blue"].get i.val i.isLt) = ["red", "green", "blue"]`
-- total

--| def List.ofFnM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} {n : Nat} [Monad m]
--|    (f : Fin n → m α) : m (List α)
--|   Creates a list wrapped in a monad by applying the monadic function `f : Fin n → m α` to each
--|   potential index in order, starting at `0`.
-- skip: monadic

/-! ## Tags of operations not declared in this module -/
