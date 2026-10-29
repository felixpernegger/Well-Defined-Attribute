module

public import Init.Data.Array.BasicAux
import all Init.Data.Array.BasicAux
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Prod

/-!
# Well-definedness tags for `Init.Data.Array.BasicAux`

Mirror of `Init.Data.Array.BasicAux` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Array.BasicAux`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.mapM'.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    [Monad m] (f : α → m β) (as : Array α) : m { bs // bs.size = as.size }
--|   Applies the monadic action `f` to every element in the array, left-to-right, and returns the
--|   array of results. Furthermore, the resulting array's type guarantees that it contains the same
--|   number of elements as the input array.
-- skip: monadic

--| def Array.mapMonoM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Monad m]
--|    (as : Array α) (f : α → m α) : m (Array α)
--|   Applies a monadic function to each element of an array, returning the array of results. The
--|   function is monomorphic: it is required to return a value of the same type. The internal
--|   implementation uses pointer equality, and does not allocate a new array if the result of each
--|   function call is pointer-equal to its argument.
-- skip: monadic

--| def Array.mapMono.{u_1} {α : Type u_1} (as : Array α) (f : α → α) : Array α
--|   Applies a function to each element of an array, returning the array of results. The function
--|   is monomorphic: it is required to return a value of the same type. The internal implementation
--|   uses pointer equality, and does not allocate a new array if the result of each function call
--|   is pointer-equal to its argument.
-- total

/-! ## Tags of operations not declared in this module -/
