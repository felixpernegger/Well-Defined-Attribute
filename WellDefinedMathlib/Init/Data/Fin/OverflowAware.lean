module

public import Init.Data.Fin.OverflowAware
import all Init.Data.Fin.OverflowAware
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Lemmas

/-!
# Well-definedness tags for `Init.Data.Fin.OverflowAware`

Mirror of `Init.Data.Fin.OverflowAware` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Fin.OverflowAware`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Fin.addNat? {n : Nat} (i : Fin n) (m : Nat) : Option (Fin n)
--|   Overflow-aware addition of a natural number to an element of `Fin n`.
--|
--|   Examples:
--|
--|   * `(2 : Fin 3).addNat? 1 = (none : Option (Fin 3))`
--|
--|   * `(2 : Fin 4).addNat? 1 = (some 3 : Option (Fin 4))`
-- total

/-! ## Tags of operations not declared in this module -/
