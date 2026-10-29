module

public import Init.Data.List.ToArrayImpl
import all Init.Data.List.ToArrayImpl
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Basic

/-!
# Well-definedness tags for `Init.Data.List.ToArrayImpl`

Mirror of `Init.Data.List.ToArrayImpl` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.List.ToArrayImpl`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.toArrayAux.{u_1} {α : Type u_1} : List α → Array α → Array α
--|   Auxiliary definition for `List.toArray`. `List.toArrayAux as r = r ++ as.toArray`
-- skip: runtime implementation of `List.toArray`

--| def List.toArrayImpl.{u_1} {α : Type u_1} (xs : List α) : Array α
--|   Converts a `List α` into an `Array α` by repeatedly pushing elements from the list onto an
--|   empty array. `O(|xs|)`.
--|
--|   Use `List.toArray` instead of calling this function directly. At runtime, this operation
--|   implements both `List.toArray` and `Array.mk`.
-- skip: runtime implementation of `List.toArray`

/-! ## Tags of operations not declared in this module -/
