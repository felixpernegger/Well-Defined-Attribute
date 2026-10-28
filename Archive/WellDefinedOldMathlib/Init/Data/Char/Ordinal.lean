import Init.Data.Char.Ordinal
import WellDefinedOld
import WellDefinedOldMathlib.Init.Data.Char.Lemmas
import WellDefinedOldMathlib.Init.Data.Fin.Iterate
import WellDefinedOldMathlib.Init.Data.Fin.OverflowAware
import WellDefinedOldMathlib.Init.Data.Int.OfNat
import WellDefinedOldMathlib.Init.Data.Ord.Basic

/-!
# Well-definedness tags for `Init.Data.Char.Ordinal`

Mirror of `Init.Data.Char.Ordinal` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Char.Ordinal`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev Char.numSurrogates : Nat
--|   The number of surrogate code points.
-- total

--| abbrev Char.numCodePoints : Nat
--|   The size of the `Char` type.
-- total

--| def Char.ordinal (c : Char) : Fin Char.numCodePoints
--|   Packs `Char` bijectively into `Fin Char.numCodePoints` by shifting code points which are
--|   greater than the surrogate code points by the number of surrogate code points.
--|
--|   The inverse of this function is called `Char.ofOrdinal`.
-- total

--| def Char.ofOrdinal (f : Fin Char.numCodePoints) : Char
--|   Unpacks `Fin Char.numCodePoints` bijectively to `Char` by shifting code points which are
--|   greater than the surrogate code points by the number of surrogate code points.
--|
--|   The inverse of this function is called `Char.ordinal`.
-- total

--| def Char.succ? (c : Char) : Option Char
--|   Computes the next `Char`, skipping over surrogate code points \(which are not valid `Char`s\)
--|   as necessary.
--|
--|   This function is specified by its interaction with `Char.ordinal`, see `Char.succ?_eq`.
-- total

--| def Char.succMany? (m : Nat) (c : Char) : Option Char
--|   Computes the `m`-th next `Char`, skipping over surrogate code points \(which are not valid
--|   `Char`s\) as necessary.
--|
--|   This function is specified by its interaction with `Char.ordinal`, see `Char.succMany?_eq`.
-- total

/-! ## Tags of operations not declared in this module -/
