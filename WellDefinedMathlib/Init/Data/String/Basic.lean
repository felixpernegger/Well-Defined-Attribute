module

public import Init.Data.String.Basic
import all Init.Data.String.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Rat.Basic

/-!
# Well-definedness tags for `Init.Data.String.Basic`

The tags that can first be stated in `Init.Data.String.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def String.fromUTF8! (a : ByteArray) : String
--|   Decodes an array of bytes that encode a string as [UTF-8](https://en.wikipedia.org/wiki/UTF-8)
--|   into the corresponding string, or panics if the array is not a valid UTF-8 encoding of a
--|   string.
-- Panics on bytes that are not UTF-8.
declare_well_defined (a : ByteArray) : String.fromUTF8! a if String.fromUTF8? a ≠ none by
  · unfold String.fromUTF8? at h_wd
    simp [h] at h_wd

--| def String.Slice.slice! (s : String.Slice) (newStart newEnd : s.Pos) : String.Slice
--|   Given a slice and two valid positions within the slice, obtain a new slice on the same
--|   underlying string formed by the new bounds, or panic if the given end is strictly less than
--|   the given start.
-- Panics if the end is before the start.
declare_well_defined (s : String.Slice) (p₁ p₂ : s.Pos) : s.slice! p₁ p₂ if p₁ ≤ p₂

--| def String.Slice.Pos.get! {s : String.Slice} (pos : s.Pos) : Char
--|   Returns the byte at the given position in the string, or panics if the position is the end
--|   position.
-- Panics (value `default`) at the past-the-end position.
declare_well_defined {s : String.Slice} (pos : s.Pos) : pos.get! if pos ≠ s.endPos

--| def String.Pos.get! {s : String} (pos : s.Pos) : Char
--|   Returns the character at the position `pos` of a string, or panics if the position is the
--|   past-the-end position.
--|
--|   This function is overridden with an efficient implementation in runtime code.
-- Panics (value `default`) at the past-the-end position.
declare_well_defined {s : String} (pos : s.Pos) : pos.get! if pos ≠ s.endPos by
  · intro h'
    apply h_wd
    simpa using h'

--| def String.Slice.Pos.next! {s : String.Slice} (pos : s.Pos) : s.Pos
--|   Advances a valid position on a slice to the next valid position, or panics if the given
--|   position is the past-the-end position.
-- Panics (value `default`) at the past-the-end position.
declare_well_defined {s : String.Slice} (pos : s.Pos) : pos.next! if pos ≠ s.endPos

--| def String.Pos.next! {s : String} (pos : s.Pos) : s.Pos
--|   Advances a valid position on a string to the next valid position, or panics if the given
--|   position is the past-the-end position.
-- Panics (value `default`) at the past-the-end position.
declare_well_defined {s : String} (pos : s.Pos) : pos.next! if pos ≠ s.endPos by
  · intro h'
    apply h_wd
    simpa using h'

--| def String.pos! (s : String) (off : String.Pos.Raw) : s.Pos
--|   Constructs a valid position `s` from a position, panicking if the position is not valid.
-- Panics at an invalid position.
declare_well_defined (s : String) (off : String.Pos.Raw) : s.pos! off if String.Pos.Raw.isValid s off

--| def String.Pos.Raw.get (s : String) (p : String.Pos.Raw) : Char
--|   Returns the character at position `p` of a string. If `p` is not a valid position, returns the
--|   fallback value `(default : Char)`, which is `'A'`, but does not panic.
--|
--|   This function is overridden with an efficient implementation in runtime code. See
--|   `String.Pos.Raw.utf8GetAux` for the reference implementation.
--|
--|   This is a legacy function. The recommended alternative is `String.Pos.get`, combined with
--|   …
-- `(default : Char) = 'A'` at an invalid or past-the-end position.
declare_well_defined (s : String) (p : String.Pos.Raw) : String.Pos.Raw.get s p if
    [String.Pos.Raw.isValid s p, String.Pos.Raw.atEnd s p = false]

--| def String.get (s : String) (p : String.Pos.Raw) : Char
-- Deprecated synonym of `String.Pos.Raw.get`.
declare_well_defined (s : String) (p : String.Pos.Raw) : String.get s p if
    [String.Pos.Raw.isValid s p, String.Pos.Raw.atEnd s p = false]

--| def String.Pos.Raw.get! (s : String) (p : String.Pos.Raw) : Char
--|   Returns the character at position `p` of a string. Panics if `p` is not a valid position.
--|
--|   See `String.pos?` and `String.Pos.get` for a safer alternative.
--|
--|   This function is overridden with an efficient implementation in runtime code. See
--|   `String.utf8GetAux` for the reference implementation.
--|
--|   …
-- Panics at an invalid or past-the-end position.
declare_well_defined (s : String) (p : String.Pos.Raw) : String.Pos.Raw.get! s p if
    [String.Pos.Raw.isValid s p, String.Pos.Raw.atEnd s p = false]

--| def String.get! (s : String) (p : String.Pos.Raw) : Char
-- Deprecated synonym of `String.Pos.Raw.get!`.
declare_well_defined (s : String) (p : String.Pos.Raw) : String.get! s p if
    [String.Pos.Raw.isValid s p, String.Pos.Raw.atEnd s p = false]

--| def String.slice! (s : String) (p₁ p₂ : s.Pos) : String.Slice
--|   Given a string and two valid positions within the string, obtain a slice on the string formed
--|   by the new bounds, or panic if the given end is strictly less than the given start.
-- Panics if the end is before the start.
declare_well_defined (s : String) (p₁ p₂ : s.Pos) : s.slice! p₁ p₂ if p₁ ≤ p₂ by
  · simpa using h_wd

/-! ## Tags of operations not declared in this module -/
