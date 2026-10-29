module

public import Init.Data.Array.OfFn
import all Init.Data.Array.OfFn
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Attach
public import WellDefinedMathlib.Init.Data.List.FinRange

/-!
# Well-definedness tags for `Init.Data.Array.OfFn`

Mirror of `Init.Data.Array.OfFn` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Array.OfFn`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.ofFnM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} {n : Nat} [Monad m]
--|    (f : Fin n → m α) : m (Array α)
--|   Construct (in a monadic context) an array by applying a monadic function to each index.
-- skip: monadic

/-! ## Tags of operations not declared in this module -/
