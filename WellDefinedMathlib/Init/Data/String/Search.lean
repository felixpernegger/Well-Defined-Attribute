module

public import Init.Data.String.Search
import all Init.Data.String.Search
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Lex.Basic
public import WellDefinedMathlib.Init.Data.Order.Ord
public import WellDefinedMathlib.Init.Data.String.Basic
public import WellDefinedMathlib.Init.Data.Vector.Basic

/-!
# Well-definedness tags for `Init.Data.String.Search`

Mirror of `Init.Data.String.Search` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.String.Search`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def String.replace.{u_1} {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] {α : Type u_1}
--|    [String.ToSlice α] (s : String) (pattern : ρ)
--|    [String.Slice.Pattern.ToForwardSearcher pattern σ] (replacement : α) : String
--|   Constructs a new string obtained by replacing all occurrences of `pattern` with `replacement`
--|   in `s`.
--|
--|   This function is generic over all currently supported patterns. The replacement may be a
--|   `String` or a `String.Slice`.
--|
--|   Examples:
--|   …
-- total

--| def String.Slice.Pos.find? {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] {s : String.Slice} (pos : s.Pos)
--|    (pattern : ρ) [String.Slice.Pattern.ToForwardSearcher pattern σ] : Option s.Pos
--|   Finds the position of the first match of the pattern `pattern` in after the position `pos`. If
--|   there is no match `none` is returned.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   …
-- skip: string slices (byte positions)

--| def String.Slice.Pos.find {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] {s : String.Slice} (pos : s.Pos)
--|    (pattern : ρ) [String.Slice.Pattern.ToForwardSearcher pattern σ] : s.Pos
--|   Finds the position of the first match of the pattern `pattern` in after the position `pos`. If
--|   there is no match `s.endPos` is returned.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   …
-- skip: string slices (byte positions)

--| def String.Pos.find? {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] {s : String} (pos : s.Pos)
--|    (pattern : ρ) [String.Slice.Pattern.ToForwardSearcher pattern σ] : Option s.Pos
--|   Finds the position of the first match of the pattern `pattern` in after the position `pos`. If
--|   there is no match `none` is returned.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   …
-- skip: byte positions

--| def String.Pos.find {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] {s : String} (pos : s.Pos)
--|    (pattern : ρ) [String.Slice.Pattern.ToForwardSearcher pattern σ] : s.Pos
--|   Finds the position of the first match of the pattern `pattern` in after the position `pos`. If
--|   there is no match `s.endPos` is returned.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   …
-- skip: byte positions

--| def String.find? {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] (s : String) (pattern : ρ)
--|    [String.Slice.Pattern.ToForwardSearcher pattern σ] : Option s.Pos
--|   Finds the position of the first match of the pattern `pattern` in a string `s`. If there is no
--|   match `none` is returned.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   …
-- total

--| def String.find {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] (s : String) (pattern : ρ)
--|    [String.Slice.Pattern.ToForwardSearcher pattern σ] : s.Pos
--|   Finds the position of the first match of the pattern `pattern` in a slice `s`. If there is no
--|   match `s.endPos` is returned.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   …
-- total

--| def String.Slice.Pos.revFind? {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] {s : String.Slice} (pos : s.Pos)
--|    (pattern : ρ) [String.Slice.Pattern.ToBackwardSearcher pattern σ] : Option s.Pos
--|   Finds the position of the first match of the pattern `pattern` in a slice `s` that is strictly
--|   before `pos`. If there is no such match `none` is returned.
--|
--|   This function is generic over all currently supported patterns except `String`/`String.Slice`.
--|
--|   Examples:
--|
--|   …
-- skip: string slices (byte positions)

--| def String.Pos.revFind? {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] {s : String} (pos : s.Pos)
--|    (pattern : ρ) [String.Slice.Pattern.ToBackwardSearcher pattern σ] : Option s.Pos
--|   Finds the position of the first match of the pattern `pattern` in a slice `s` that is strictly
--|   before `pos`. If there is no such match `none` is returned.
--|
--|   This function is generic over all currently supported patterns except `String`/`String.Slice`.
--|
--|   Examples:
--|
--|   …
-- skip: byte positions

--| def String.revFind? {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] (s : String) (pattern : ρ)
--|    [String.Slice.Pattern.ToBackwardSearcher pattern σ] : Option s.Pos
--|   Finds the position of the first match of the pattern `pattern` in a string, starting from the
--|   end of the slice and traversing towards the start. If there is no match `none` is returned.
--|
--|   This function is generic over all currently supported patterns except `String`/`String.Slice`.
--|
--|   Examples:
--|
--|   …
-- total

--| def String.Internal.posOfImpl (s : String) (c : Char) : String.Pos.Raw
-- skip: runtime implementation

--| def String.split {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    (s : String) (pat : ρ) [String.Slice.Pattern.ToForwardSearcher pat σ] :
--|    Std.Iter String.Slice
--|   Splits a string at each subslice that matches the pattern `pat`.
--|
--|   The subslices that matched the pattern are not included in any of the resulting subslices. If
--|   multiple subslices in a row match the pattern, the resulting list will contain empty strings.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   …
-- total

--| def String.splitInclusive {ρ : Type} {σ : String.Slice → Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ToForwardSearcher pat σ] : Std.Iter String.Slice
--|   Splits a string at each subslice that matches the pattern `pat`. Unlike `split` the matched
--|   subslices are included at the end of each subslice.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   …
-- total

--| def String.contains {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ToForwardSearcher pat σ] : Bool
--|   Checks whether a string has a match of the pattern `pat` anywhere.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   * `"coffee tea water".contains Char.isWhitespace = true`
--|   …
-- total

--| def String.Internal.containsImpl (s : String) (c : Char) : Bool
-- skip: runtime implementation

--| def String.any {ρ : Type} {σ : String.Slice → Type}
--|    [(s : String.Slice) → Std.Iterator (σ s) Id (String.Slice.Pattern.SearchStep s)]
--|    [(s : String.Slice) → Std.IteratorLoop (σ s) Id Id] (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ToForwardSearcher pat σ] : Bool
--|   Checks whether a string has a match of the pattern `pat` anywhere.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   * `"coffee tea water".contains Char.isWhitespace = true`
--|   …
-- total

--| def String.Internal.anyImpl (s : String) (p : Char → Bool) : Bool
-- skip: runtime implementation

--| def String.isNat (s : String) : Bool
--|   Checks whether the string can be interpreted as the decimal representation of a natural
--|   number.
--|
--|   A slice can be interpreted as a decimal natural number if it is not empty and all the
--|   characters in it are digits.
--|
--|   Use `toNat?` or `toNat!` to convert such a slice to a natural number.
--|   …
-- total

--| def String.toNat? (s : String) : Option Nat
--|   Interprets a string as the decimal representation of a natural number, returning it. Returns
--|   `none` if the slice does not contain a decimal natural number.
--|
--|   A slice can be interpreted as a decimal natural number if it is not empty and all the
--|   characters in it are digits.
--|
--|   Use `isNat` to check whether `toNat?` would return `some`. `toNat!` is an alternative that
--|   …
-- total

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

--| def String.toInt? (s : String) : Option Int
--|   Interprets a string as the decimal representation of an integer, returning it. Returns `none`
--|   if the string does not contain a decimal integer.
--|
--|   A string can be interpreted as a decimal integer if it only consists of at least one decimal
--|   digit and optionally `-` in front. Leading `+` characters are not allowed.
--|
--|   Use `String.isInt` to check whether `String.toInt?` would return `some`. `String.toInt!` is an
--|   …
-- total

--| def String.isInt (s : String) : Bool
--|   Checks whether the string can be interpreted as the decimal representation of an integer.
--|
--|   A string can be interpreted as a decimal integer if it only consists of at least one decimal
--|   digit and optionally `-` in front. Leading `+` characters are not allowed.
--|
--|   Use `String.toInt?` or `String.toInt!` to convert such a string to an integer.
--|
--|   …
-- total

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

--| def String.front? (s : String) : Option Char
--|   Returns the first character in `s`. If `s` is empty, returns `none`.
--|
--|   Examples:
--|
--|   * `"abc".front? = some 'a'`
--|
--|   * `"".front? = none`
-- total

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

--| def String.Internal.frontImpl (s : String) : Char
-- skip: runtime implementation

--| def String.back? (s : String) : Option Char
--|   Returns the last character in `s`. If `s` is empty, returns `none`.
--|
--|   Examples:
--|
--|   * `"abc".back? = some 'c'`
--|
--|   * `"".back? = none`
-- total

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

--| def String.lines (s : String) : Std.Iter String.Slice
--|   Creates an iterator over all lines in `s` with the line ending characters `\r\n` or `\n` being
--|   stripped.
--|
--|   Examples:
--|
--|   * `"foo\r\nbar\n\nbaz\n".lines.toList  == ["foo".toSlice, "bar".toSlice, "".toSlice,
--|   "baz".toSlice]`
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
