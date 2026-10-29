module

public import Init.Data.String.Legacy
import all Init.Data.String.Legacy
public import WellDefined
public import WellDefinedMathlib.Init.Data.String.Basic

/-!
# Well-definedness tags for `Init.Data.String.Legacy`

Mirror of `Init.Data.String.Legacy` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.String.Legacy`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def String.splitAux (s : String) (p : Char → Bool) (b i : String.Pos.Raw)
--|    (r : List String) : List String
-- total

--| def String.splitToList (s : String) (p : Char → Bool) : List String
--|   Splits a string at each character for which `p` returns `true`.
--|
--|   The characters that satisfy `p` are not included in any of the resulting strings. If multiple
--|   characters in a row satisfy `p`, then the resulting list will contain empty strings.
--|
--|   This is a legacy function. Use `String.split` instead.
--|
--|   …
-- total

--| def String.splitOnAux (s sep : String) (b i j : String.Pos.Raw) (r : List String) :
--|    List String
--|   Auxiliary for `splitOn`. Preconditions:
--|   * `sep` is not empty
--|   * `b <= i` are indexes into `s`
--|   * `j` is an index into `sep`, and not at the end
--|
--|   It represents the state where we have currently parsed some split parts into `r` (in reverse
--|   order), `b` is the beginning of the string / the end of the previous match of `sep`, and the
--|   first `j` bytes of `sep` match the bytes `i-j .. i` of `s`.
-- total

--| def String.splitOn (s : String) (sep : String := " ") : List String
--|   Splits a string `s` on occurrences of the separator string `sep`. The default separator is `"
--|   "`.
--|
--|   When `sep` is empty, the result is `[s]`. When `sep` occurs in overlapping patterns, the first
--|   match is taken. There will always be exactly `n+1` elements in the returned list if there were
--|   `n` non-overlapping matches of `sep` in the string. The separators are not included in the
--|   returned substrings.
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
