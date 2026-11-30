module

public import Init.Data.Char.Ordinal
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Lex.Basic
public import WellDefinedMathlib.Init.Data.Fin.Iterate
public import WellDefinedMathlib.Init.Data.Fin.Log2
public import WellDefinedMathlib.Init.Data.Fin.OverflowAware
public import WellDefinedMathlib.Init.Data.Int.OfNat
public import WellDefinedMathlib.Init.Data.Order.Ord
public import WellDefinedMathlib.Init.Data.String.Basic

/-!
# Well-definedness tags for `Init.Data.Char.Ordinal`

Mirror of `Init.Data.Char.Ordinal` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Char.Ordinal`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
