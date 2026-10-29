module

public import Init.Data.Vector.OfFn
import all Init.Data.Vector.OfFn
public import WellDefined
public import WellDefinedMathlib.Init.Data.Vector.Attach

/-!
# Well-definedness tags for `Init.Data.Vector.OfFn`

Mirror of `Init.Data.Vector.OfFn` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Vector.OfFn`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Vector.ofFnM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} {n : Nat} [Monad m]
--|    (f : Fin n → m α) : m (Vector α n)
--|   Construct (in a monadic context) a vector by applying a monadic function to each index.
-- skip: monadic

/-! ## Tags of operations not declared in this module -/
