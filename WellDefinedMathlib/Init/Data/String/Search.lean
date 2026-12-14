module

public import Init.Data.String.Search
import all Init.Data.String.Search
public import WellDefined
public import WellDefinedMathlib.Init.Data.String.Basic
public import WellDefinedMathlib.Init.Data.Vector.Basic

/-!
# Well-definedness tags for `Init.Data.String.Search`

The tags that can first be stated in `Init.Data.String.Search` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def String.toNat! (s : String) : Nat
--|   Interprets a string as the decimal representation of a natural number, returning it. Panics if
--|   the slice does not contain a decimal natural number.
--|
--|   A slice can be interpreted as a decimal natural number if it is not empty and all the
--|   characters in it are digits.
--|
--|   Use `isNat` to check whether `toNat!` would return a value. `toNat?` is a safer alternative
--|   …
-- Panics on strings that are not a decimal natural number.
declare_well_defined (s : String) : s.toNat! if s.isNat

--| def String.toInt! (s : String) : Int
--|   Interprets a string as the decimal representation of an integer, returning it. Panics if the
--|   string does not contain a decimal integer.
--|
--|   A string can be interpreted as a decimal integer if it only consists of at least one decimal
--|   digit and optionally `-` in front. Leading `+` characters are not allowed.
--|
--|   Use `String.isInt` to check whether `String.toInt!` would return a value. `String.toInt?` is a
--|   …
-- Panics on strings that are not a decimal integer.
declare_well_defined (s : String) : s.toInt! if s.isInt

--| def String.front (s : String) : Char
--|   Returns the first character in `s`. If `s = ""`, returns `(default : Char)`.
--|
--|   Examples:
--|
--|   * `"abc".front = 'a'`
--|
--|   * `"".front = (default : Char)`
-- `(default : Char) = 'A'` on the empty string.
declare_well_defined (s : String) : s.front if s ≠ ""

--| def String.back (s : String) : Char
--|   Returns the last character in `s`. If `s = ""`, returns `(default : Char)`.
--|
--|   Examples:
--|
--|   * `"abc".back = 'c'`
--|
--|   * `"".back = (default : Char)`
-- `(default : Char) = 'A'` on the empty string.
declare_well_defined (s : String) : s.back if s ≠ ""

/-! ## Tags of operations not declared in this module -/
