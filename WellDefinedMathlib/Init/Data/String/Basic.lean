module

public import Init.Data.String.Basic
import all Init.Data.String.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Char.Lemmas

/-!
# Well-definedness tags for `Init.Data.String.Basic`

Mirror of `Init.Data.String.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.String.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ByteArray.utf8Decode? (b : ByteArray) : Option (Array Char)
--|   Decodes a sequence of characters from their UTF-8 representation. Returns `none` if the bytes
--|   are not a sequence of Unicode scalar values.
-- skip: UTF-8 bytes

--| def ByteArray.utf8Decode?.go (b : ByteArray) (i : Nat) (acc : Array Char)
--|    (hi : i ≤ b.size) : Option (Array Char)
-- skip: UTF-8 bytes

--| def ByteArray.validateUTF8 (b : ByteArray) : Bool
-- skip: UTF-8 bytes

--| def ByteArray.validateUTF8.go (b : ByteArray) (i : Nat) (hi : i ≤ b.size) : Bool
-- skip: UTF-8 bytes

--| def String.fromUTF8? (a : ByteArray) : Option String
--|   Decodes an array of bytes that encode a string as [UTF-8](https://en.wikipedia.org/wiki/UTF-8)
--|   into the corresponding string, or returns `none` if the array is not a valid UTF-8 encoding of
--|   a string.
-- total

--| def String.fromUTF8! (a : ByteArray) : String
--|   Decodes an array of bytes that encode a string as [UTF-8](https://en.wikipedia.org/wiki/UTF-8)
--|   into the corresponding string, or panics if the array is not a valid UTF-8 encoding of a
--|   string.
-- Panics on bytes that are not UTF-8.
declare_well_defined (a : ByteArray) : String.fromUTF8! a if String.fromUTF8? a ≠ none by
  · unfold String.fromUTF8? at h_wd
    simp [h] at h_wd

--| def String.Internal.toArray (b : String) : Array Char
-- skip: runtime implementation

--| def String.toList (s : String) : List Char
--|   Converts a string to a list of characters.
--|
--|   Since strings are represented as dynamic arrays of bytes containing the string encoded using
--|   UTF-8, this operation takes time and space linear in the length of the string.
--|
--|   Examples:
--|   * `"abc".toList = ['a', 'b', 'c']`
--|   …
-- total

--| def String.data (b : String) : List Char
--|   Converts a string to a list of characters.
--|
--|   Since strings are represented as dynamic arrays of bytes containing the string encoded using
--|   UTF-8, this operation takes time and space linear in the length of the string.
--|
--|   Examples:
--|   * `"abc".toList = ['a', 'b', 'c']`
--|   …
-- total

--| instance String.instLT : LT String

--| def String.le (a b : String) : Prop
--|   Non-strict inequality on strings, typically used via the `≤` operator.
--|
--|   `a ≤ b` is defined to mean `¬ b < a`.
-- total

--| instance String.instLE : LE String

--| def String.Pos.Raw.isValid (s : String) (p : String.Pos.Raw) : Bool
--|   Returns `true` if `p` is a valid UTF-8 position in the string `s`.
--|
--|   This means that `p ≤ s.rawEndPos` and `p` lies on a UTF-8 character boundary. At runtime, this
--|   operation takes constant time.
--|
--|   Examples:
--|   * `String.Pos.isValid "abc" ⟨0⟩ = true`
--|   …
-- skip: byte positions

--| def String.extract {s : String} (b e : s.Pos) : String
--|   Copies a region of a string to a new string.
--|
--|   The region of `s` from `b` (inclusive) to `e` (exclusive) is copied to a newly-allocated
--|   `String`.
--|
--|   If `b`'s offset is greater than or equal to that of `e`, then the resulting string is `""`.
--|
--|   If possible, prefer `String.slice`, which avoids the allocation.
-- total

--| def String.Pos.extract {s : String} (b e : s.Pos) : String
-- skip: byte positions

--| def String.Slice.copy (s : String.Slice) : String
--|   Creates a `String` from a `String.Slice` by copying the bytes.
-- skip: string slices (byte positions)

--| def String.Pos.Raw.isValidForSlice (s : String.Slice) (p : String.Pos.Raw) : Bool
--|   Efficiently checks whether a position is at a UTF-8 character boundary of the slice `s`.
-- skip: byte positions

--| def String.Slice.Pos.str {s : String.Slice} (pos : s.Pos) : s.str.Pos
--|   Given a valid position on a slice `s`, obtains the corresponding valid position on the
--|   underlying string `s.str`.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.ofStr {s : String.Slice} (pos : s.str.Pos)
--|    (h₁ : s.startInclusive ≤ pos) (h₂ : pos ≤ s.endExclusive) : s.Pos
--|   Given a valid position on `s.str` which is within the bounds of the slice `s`, obtains the
--|   corresponding valid position on `s`.
-- skip: string slices (byte positions)

--| def String.Slice.sliceFrom (s : String.Slice) (pos : s.Pos) : String.Slice
--|   Given a slice and a valid position within the slice, obtain a new slice on the same underlying
--|   string by replacing the start of the slice with the given position.
-- skip: string slices (byte positions)

--| def String.Slice.replaceStart (s : String.Slice) (pos : s.Pos) : String.Slice
-- skip: string slices (byte positions)

--| def String.Slice.sliceTo (s : String.Slice) (pos : s.Pos) : String.Slice
--|   Given a slice and a valid position within the slice, obtain a new slice on the same underlying
--|   string by replacing the end of the slice with the given position.
-- skip: string slices (byte positions)

--| def String.Slice.replaceEnd (s : String.Slice) (pos : s.Pos) : String.Slice
-- skip: string slices (byte positions)

--| def String.Slice.slice (s : String.Slice) (newStart newEnd : s.Pos)
--|    (h : newStart ≤ newEnd) : String.Slice
--|   Given a slice and two valid positions within the slice, obtain a new slice on the same
--|   underlying string formed by the new bounds.
-- skip: string slices (byte positions)

--| def String.Slice.replaceStartEnd (s : String.Slice) (newStart newEnd : s.Pos)
--|    (h : newStart ≤ newEnd) : String.Slice
-- skip: string slices (byte positions)

--| def String.Slice.slice? (s : String.Slice) (newStart newEnd : s.Pos) : Option String.Slice
--|   Given a slice and two valid positions within the slice, obtain a new slice on the same
--|   underlying string formed by the new bounds, or `none` if the given end is strictly less than
--|   the given start.
-- skip: string slices (byte positions)

--| def String.Slice.slice! (s : String.Slice) (newStart newEnd : s.Pos) : String.Slice
--|   Given a slice and two valid positions within the slice, obtain a new slice on the same
--|   underlying string formed by the new bounds, or panic if the given end is strictly less than
--|   the given start.
-- Panics if the end is before the start.
declare_well_defined (s : String.Slice) (p₁ p₂ : s.Pos) : s.slice! p₁ p₂ if p₁ ≤ p₂

--| def String.Slice.replaceStartEnd! (s : String.Slice) (newStart newEnd : s.Pos) :
--|    String.Slice
-- skip: string slices (byte positions)

--| def String.decodeChar (s : String) (byteIdx : Nat)
--|    (h : (s.toByteArray.utf8DecodeChar? byteIdx).isSome = true) : Char
-- skip: UTF-8 bytes

--| def String.Slice.Pos.get {s : String.Slice} (pos : s.Pos) (h : pos ≠ s.endPos) : Char
--|   Obtains the character at the given position in the string.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.get? {s : String.Slice} (pos : s.Pos) : Option Char
--|   Returns the byte at the given position in the string, or `none` if the position is the end
--|   position.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.get! {s : String.Slice} (pos : s.Pos) : Char
--|   Returns the byte at the given position in the string, or panics if the position is the end
--|   position.
-- Panics (value `default`) at the past-the-end position.
declare_well_defined {s : String.Slice} (pos : s.Pos) : pos.get! if pos ≠ s.endPos

--| def String.Pos.toSlice {s : String} (pos : s.Pos) : s.toSlice.Pos
--|   Turns a valid position on the string `s` into a valid position on the slice `s.toSlice`.
-- skip: byte positions

--| def String.Pos.ofToSlice {s : String} (pos : s.toSlice.Pos) : s.Pos
--|   Given a string `s`, turns a valid position on the slice `s.toSlice` into a valid position on
--|   the string `s`.
-- skip: byte positions

--| def String.Pos.get {s : String} (pos : s.Pos) (h : pos ≠ s.endPos) : Char
--|   Returns the character at the position `pos` of a string, taking a proof that `p` is not the
--|   past-the-end position.
--|
--|   This function is overridden with an efficient implementation in runtime code.
--|
--|   Examples:
--|   * `("abc".pos ⟨1⟩ (by decide)).get (by decide) = 'b'`
--|   * `("L∃∀N".pos ⟨1⟩ (by decide)).get (by decide) = '∃'`
-- skip: byte positions

--| def String.Pos.get? {s : String} (pos : s.Pos) : Option Char
--|   Returns the character at the position `pos` of a string, or `none` if the position is the
--|   past-the-end position.
--|
--|   This function is overridden with an efficient implementation in runtime code.
-- skip: byte positions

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

--| def String.Pos.byte {s : String} (pos : s.Pos) (h : pos ≠ s.endPos) : UInt8
--|   Returns the byte at the position `pos` of a string.
-- skip: byte positions

--| def String.Pos.ofCopy {s : String.Slice} (pos : s.copy.Pos) : s.Pos
--|   Given a slice `s` and a position on `s.copy`, obtain the corresponding position on `s`.
-- skip: byte positions

--| def String.Slice.Pos.copy {s : String.Slice} (pos : s.Pos) : s.copy.Pos
--|   Given a slice `s` and a position on `s`, obtain the corresponding position on `s.copy.`
-- skip: string slices (byte positions)

--| def String.Slice.Pos.toCopy {s : String.Slice} (pos : s.Pos) : s.copy.Pos
-- skip: string slices (byte positions)

--| def String.Slice.Pos.ofSliceFrom {s : String.Slice} {p₀ : s.Pos}
--|    (pos : (s.sliceFrom p₀).Pos) : s.Pos
--|   Given a position in `s.sliceFrom p₀`, obtain the corresponding position in `s`.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.ofReplaceStart {s : String.Slice} {p₀ : s.Pos}
--|    (pos : (s.sliceFrom p₀).Pos) : s.Pos
-- skip: string slices (byte positions)

--| def String.Slice.Pos.sliceFrom {s : String.Slice} (p₀ pos : s.Pos) (h : p₀ ≤ pos) :
--|    (s.sliceFrom p₀).Pos
--|   Given a position in `s` that is at least `p₀`, obtain the corresponding position in
--|   `s.sliceFrom p₀`.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.toReplaceStart {s : String.Slice} (p₀ pos : s.Pos) (h : p₀ ≤ pos) :
--|    (s.sliceFrom p₀).Pos
-- skip: string slices (byte positions)

--| def String.Slice.Pos.ofSliceTo {s : String.Slice} {p₀ : s.Pos}
--|    (pos : (s.sliceTo p₀).Pos) : s.Pos
--|   Given a position in `s.sliceTo p₀`, obtain the corresponding position in `s`.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.ofReplaceEnd {s : String.Slice} {p₀ : s.Pos}
--|    (pos : (s.sliceTo p₀).Pos) : s.Pos
-- skip: string slices (byte positions)

--| def String.Slice.Pos.sliceTo {s : String.Slice} (p₀ pos : s.Pos) (h : pos ≤ p₀) :
--|    (s.sliceTo p₀).Pos
--|   Given a position in `s` that is at most `p₀`, obtain the corresponding position in `s.sliceTo
--|   p₀`.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.toReplaceEnd {s : String.Slice} (p₀ pos : s.Pos) (h : pos ≤ p₀) :
--|    (s.sliceTo p₀).Pos
-- skip: string slices (byte positions)

--| def String.Slice.Pos.next {s : String.Slice} (pos : s.Pos) (h : pos ≠ s.endPos) : s.Pos
--|   Advances a valid position on a slice to the next valid position, given a proof that the
--|   position is not the past-the-end position, which guarantees that such a position exists.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.next? {s : String.Slice} (pos : s.Pos) : Option s.Pos
--|   Advances a valid position on a slice to the next valid position, or returns `none` if the
--|   given position is the past-the-end position.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.next! {s : String.Slice} (pos : s.Pos) : s.Pos
--|   Advances a valid position on a slice to the next valid position, or panics if the given
--|   position is the past-the-end position.
-- Panics (value `default`) at the past-the-end position.
declare_well_defined {s : String.Slice} (pos : s.Pos) : pos.next! if pos ≠ s.endPos

--| def String.Slice.Pos.prevAux {s : String.Slice} (pos : s.Pos) (h : pos ≠ s.startPos) :
--|    String.Pos.Raw
-- skip: string slices (byte positions)

--| def String.Slice.Pos.prevAux.go {s : String.Slice} (off : Nat)
--|    (h₁ : off < s.utf8ByteSize) : String.Pos.Raw
-- skip: string slices (byte positions)

--| def String.Slice.pos (s : String.Slice) (off : String.Pos.Raw)
--|    (h : String.Pos.Raw.IsValidForSlice s off) : s.Pos
--|   Constructs a valid position on `s` from a position and a proof that it is valid.
-- skip: string slices (byte positions)

--| def String.Slice.pos? (s : String.Slice) (off : String.Pos.Raw) : Option s.Pos
--|   Constructs a valid position on `s` from a position, returning `none` if the position is not
--|   valid.
-- skip: string slices (byte positions)

--| def String.Slice.pos! (s : String.Slice) (off : String.Pos.Raw) : s.Pos
--|   Constructs a valid position `s` from a position, panicking if the position is not valid.
-- skip: string slices (byte positions)

--| def String.Pos.next {s : String} (pos : s.Pos) (h : pos ≠ s.endPos) : s.Pos
--|   Advances a valid position on a string to the next valid position, given a proof that the
--|   position is not the past-the-end position, which guarantees that such a position exists.
-- skip: byte positions

--| def String.Pos.next? {s : String} (pos : s.Pos) : Option s.Pos
--|   Advances a valid position on a string to the next valid position, or returns `none` if the
--|   given position is the past-the-end position.
-- skip: byte positions

--| def String.Pos.next! {s : String} (pos : s.Pos) : s.Pos
--|   Advances a valid position on a string to the next valid position, or panics if the given
--|   position is the past-the-end position.
-- Panics (value `default`) at the past-the-end position.
declare_well_defined {s : String} (pos : s.Pos) : pos.next! if pos ≠ s.endPos by
  · intro h'
    apply h_wd
    simpa using h'

--| def String.pos (s : String) (off : String.Pos.Raw) (h : String.Pos.Raw.IsValid s off) :
--|    s.Pos
--|   Constructs a valid position on `s` from a position and a proof that it is valid.
-- total

--| def String.pos? (s : String) (off : String.Pos.Raw) : Option s.Pos
--|   Constructs a valid position on `s` from a position, returning `none` if the position is not
--|   valid.
-- total

--| def String.pos! (s : String) (off : String.Pos.Raw) : s.Pos
--|   Constructs a valid position `s` from a position, panicking if the position is not valid.
-- Panics at an invalid position.
declare_well_defined (s : String) (off : String.Pos.Raw) : s.pos! off if String.Pos.Raw.isValid s off

--| def String.Slice.Pos.cast {s t : String.Slice} (pos : s.Pos) (h : s.copy = t.copy) : t.Pos
--|   Constructs a valid position on `t` from a valid position on `s` and a proof that `s.copy =
--|   t.copy`.
-- skip: string slices (byte positions)

--| def String.Pos.cast {s t : String} (pos : s.Pos) (h : s = t) : t.Pos
--|   Constructs a valid position on `t` from a valid position on `s` and a proof that `s = t`.
-- skip: byte positions

--| def String.Pos.Raw.utf8GetAux : List Char → String.Pos.Raw → String.Pos.Raw → Char
-- skip: byte positions

--| abbrev String.utf8GetAux : List Char → String.Pos.Raw → String.Pos.Raw → Char
-- skip: UTF-8 bytes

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

--| def String.Pos.Raw.utf8GetAux? : List Char → String.Pos.Raw → String.Pos.Raw → Option Char
-- skip: byte positions

--| abbrev String.utf8GetAux? : List Char → String.Pos.Raw → String.Pos.Raw → Option Char
-- skip: UTF-8 bytes

--| def String.Pos.Raw.get? : String → String.Pos.Raw → Option Char
--|   Returns the character at position `p` of a string. If `p` is not a valid position, returns
--|   `none`.
--|
--|   This function is overridden with an efficient implementation in runtime code. See
--|   `String.utf8GetAux?` for the reference implementation.
--|
--|   This is a legacy function. The recommended alternative is `String.Pos.get`, combined with
--|   …
-- skip: byte positions

--| def String.get? : String → String.Pos.Raw → Option Char
-- total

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

--| def String.Pos.Raw.utf8SetAux (c' : Char) :
--|    List Char → String.Pos.Raw → String.Pos.Raw → List Char
-- skip: byte positions

--| abbrev String.utf8SetAux (c' : Char) :
--|    List Char → String.Pos.Raw → String.Pos.Raw → List Char
-- skip: UTF-8 bytes

--| def String.Slice.Pos.nextFast {s : String.Slice} (pos : s.Pos) (h : pos ≠ s.endPos) :
--|    s.Pos
-- skip: string slices (byte positions)

--| def String.sliceTo (s : String) (p : s.Pos) : String.Slice
--|   The slice from the beginning of `s` up to `p` (exclusive).
-- total

--| def String.replaceEnd (s : String) (p : s.Pos) : String.Slice
-- total

--| def String.sliceFrom (s : String) (p : s.Pos) : String.Slice
--|   The slice from `p` (inclusive) up to the end of `s`.
-- total

--| def String.replaceStart (s : String) (p : s.Pos) : String.Slice
-- total

--| def String.slice (s : String) (startInclusive endExclusive : s.Pos)
--|    (h : startInclusive ≤ endExclusive) : String.Slice
--|   Given a string and two valid positions within the string, obtain a slice on the string formed
--|   by the two positions.
--|
--|   This happens to be equivalent to the constructor of `String.Slice`.
-- total

--| def String.slice? (s : String) (startInclusive endExclusive : s.Pos) : Option String.Slice
--|   Given a string and two valid positions within the string, obtain a slice on the string formed
--|   by the new bounds, or return `none` if the given end is strictly less then the given start.
-- total

--| def String.slice! (s : String) (p₁ p₂ : s.Pos) : String.Slice
--|   Given a string and two valid positions within the string, obtain a slice on the string formed
--|   by the new bounds, or panic if the given end is strictly less than the given start.
-- Panics if the end is before the start.
declare_well_defined (s : String) (p₁ p₂ : s.Pos) : s.slice! p₁ p₂ if p₁ ≤ p₂ by
  · simpa using h_wd

--| def String.replaceStartEnd! (s : String) (p₁ p₂ : s.Pos) : String.Slice
-- total

--| def String.Pos.ofSliceFrom {s : String} {p₀ : s.Pos} (pos : (s.sliceFrom p₀).Pos) : s.Pos
--|   Given a position in `s.sliceFrom p₀`, obtain the corresponding position in `s`.
-- skip: byte positions

--| def String.Pos.ofReplaceStart {s : String} {p₀ : s.Pos} (pos : (s.sliceFrom p₀).Pos) :
--|    s.Pos
-- skip: byte positions

--| def String.Pos.sliceFrom {s : String} (p₀ pos : s.Pos) (h : p₀ ≤ pos) :
--|    (s.sliceFrom p₀).Pos
--|   Given a position in `s` that is at least `p₀`, obtain the corresponding position in
--|   `s.sliceFrom p₀`.
-- skip: byte positions

--| def String.Pos.toReplaceStart {s : String} (p₀ pos : s.Pos) (h : p₀ ≤ pos) :
--|    (s.sliceFrom p₀).Pos
-- skip: byte positions

--| def String.Pos.ofSliceTo {s : String} {p₀ : s.Pos} (pos : (s.sliceTo p₀).Pos) : s.Pos
--|   Given a position in `s.sliceTo p₀`, obtain the corresponding position in `s`.
-- skip: byte positions

--| def String.Pos.ofReplaceEnd {s : String} {p₀ : s.Pos} (pos : (s.sliceTo p₀).Pos) : s.Pos
-- skip: byte positions

--| def String.Pos.sliceTo {s : String} (p₀ pos : s.Pos) (h : pos ≤ p₀) : (s.sliceTo p₀).Pos
--|   Given a position in `s` that is at most `p₀`, obtain the corresponding position in `s.sliceTo
--|   p₀`.
-- skip: byte positions

--| def String.Pos.toReplaceEnd {s : String} (p₀ pos : s.Pos) (h : pos ≤ p₀) :
--|    (s.sliceTo p₀).Pos
-- skip: byte positions

--| def String.Slice.Pos.ofSlice {s : String.Slice} {p₀ p₁ : s.Pos} {h : p₀ ≤ p₁}
--|    (pos : (s.slice p₀ p₁ h).Pos) : s.Pos
--|   Given a position in `s.slice p₀ p₁ h`, obtain the corresponding position in `s`.
-- skip: string slices (byte positions)

--| def String.Pos.ofSlice {s : String} {p₀ p₁ : s.Pos} {h : p₀ ≤ p₁}
--|    (pos : (s.slice p₀ p₁ h).Pos) : s.Pos
--|   Given a position in `s.slice p₀ p₁ h`, obtain the corresponding position in `s`.
-- skip: byte positions

--| def String.Slice.Pos.slice {s : String.Slice} (pos p₀ p₁ : s.Pos) (h₁ : p₀ ≤ pos)
--|    (h₂ : pos ≤ p₁) : (s.slice p₀ p₁ ⋯).Pos
--|   Given a position in `s` that is between `p₀` and `p₁`, obtain the corresponding position in
--|   `s.slice p₀ p₁ h`.
-- skip: string slices (byte positions)

--| def String.Pos.slice {s : String} (pos p₀ p₁ : s.Pos) (h₁ : p₀ ≤ pos) (h₂ : pos ≤ p₁) :
--|    (s.slice p₀ p₁ ⋯).Pos
--|   Given a position in `s` that is between `p₀` and `p₁`, obtain the corresponding position in
--|   `s.slice p₀ p₁ h`.
-- skip: byte positions

--| def String.Slice.Pos.sliceOrPanic {s : String.Slice} (pos p₀ p₁ : s.Pos) {h : p₀ ≤ p₁} :
--|    (s.slice p₀ p₁ h).Pos
--|   Given a position in `s`, obtain the corresponding position in `s.slice p₀ p₁ h`, or panic if
--|   `pos` is not between `p₀` and `p₁`.
-- skip: string slices (byte positions)

--| def String.Pos.sliceOrPanic {s : String} (pos p₀ p₁ : s.Pos) {h : p₀ ≤ p₁} :
--|    (s.slice p₀ p₁ h).Pos
--|   Given a position in `s`, obtain the corresponding position in `s.slice p₀ p₁ h`, or panic if
--|   `pos` is not between `p₀` and `p₁`.
-- skip: byte positions

--| def String.Slice.Pos.ofSlice! {s : String.Slice} {p₀ p₁ : s.Pos}
--|    (pos : (s.slice! p₀ p₁).Pos) : s.Pos
--|   Given a position in `s.slice! p₀ p₁`, obtain the corresponding position in `s`, or panic if
--|   taking `s.slice! p₀ p₁` already panicked.
-- skip: string slices (byte positions)

--| def String.Pos.ofSlice! {s : String} {p₀ p₁ : s.Pos} (pos : (s.slice! p₀ p₁).Pos) : s.Pos
--|   Given a position in `s.slice! p₀ p₁`, obtain the corresponding position in `s`, or panic if
--|   taking `s.slice! p₀ p₁` already panicked.
-- skip: byte positions

--| def String.Slice.Pos.slice! {s : String.Slice} (pos p₀ p₁ : s.Pos) : (s.slice! p₀ p₁).Pos
--|   Given a position in `s`, obtain the corresponding position in `s.slice! p₀ p₁ h`, or panic if
--|   taking `s.slice! p₀ p₁` already panicked or if the position is not between `p₀` and `p₁`.
-- skip: string slices (byte positions)

--| def String.Pos.slice! {s : String} (pos p₀ p₁ : s.Pos) : (s.slice! p₀ p₁).Pos
--|   Given a position in `s`, obtain the corresponding position in `s.slice! p₀ p₁ h`, or panic if
--|   taking `s.slice! p₀ p₁` already panicked or if the position is not between `p₀` and `p₁`.
-- skip: byte positions

--| def String.Slice.extract (s : String.Slice) (p₀ p₁ : s.Pos) : String
--|   Copies a region of a slice to a new string.
--|
--|   The region of `s` from `b` (inclusive) to `e` (exclusive) is copied to a newly-allocated
--|   `String`.
--|
--|   If `b`'s offset is greater than or equal to that of `e`, then the resulting string is `""`.
--|
--|   If possible, prefer `Slice.slice`, which avoids the allocation.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.nextn {s : String.Slice} (p : s.Pos) (n : Nat) : s.Pos
--|   Advances the position `p` `n` times.
--|
--|   If this would move `p` past the end of `s`, the result is `s.endPos`.
-- skip: string slices (byte positions)

--| def String.Pos.nextn {s : String} (p : s.Pos) (n : Nat) : s.Pos
--|   Advances the position `p` `n` times.
--|
--|   If this would move `p` past the end of `s`, the result is `s.endPos`.
-- skip: byte positions

--| def String.Pos.Raw.next (s : String) (p : String.Pos.Raw) : String.Pos.Raw
--|   Returns the next position in a string after position `p`. If `p` is not a valid position or `p
--|   = s.endPos`, returns the position one byte after `p`.
--|
--|   A run-time bounds check is performed to determine whether `p` is at the end of the string. If
--|   a bounds check has already been performed, use `String.next'` to avoid a repeated check.
--|
--|   This is a legacy function. The recommended alternative is `String.Pos.next` or one of its
--|   …
-- skip: byte positions

--| def String.next (s : String) (p : String.Pos.Raw) : String.Pos.Raw
-- total

--| def String.Pos.Raw.utf8PrevAux :
--|    List Char → String.Pos.Raw → String.Pos.Raw → String.Pos.Raw
-- skip: byte positions

--| abbrev String.utf8PrevAux : List Char → String.Pos.Raw → String.Pos.Raw → String.Pos.Raw
-- skip: UTF-8 bytes

--| def String.Pos.Raw.prev : String → String.Pos.Raw → String.Pos.Raw
--|   Returns the position in a string before a specified position, `p`. If `p = ⟨0⟩`, returns `0`.
--|   If `p` is greater than `rawEndPos`, returns the position one byte before `p`. Otherwise, if
--|   `p` occurs in the middle of a multi-byte character, returns the beginning position of that
--|   character.
--|
--|   For example, `"L∃∀N".prev ⟨3⟩` is `⟨1⟩`, since byte 3 occurs in the middle of the multi-byte
--|   character `'∃'` that starts at byte 1.
--|   …
-- skip: byte positions

--| def String.prev : String → String.Pos.Raw → String.Pos.Raw
-- total

--| def String.Pos.Raw.atEnd : String → String.Pos.Raw → Bool
--|   Returns `true` if a specified byte position is greater than or equal to the position which
--|   points to the end of a string. Otherwise, returns `false`.
--|
--|   Examples:
--|   * `(0 |> "abc".next |> "abc".next |> "abc".atEnd) = false`
--|   * `(0 |> "abc".next |> "abc".next |> "abc".next |> "abc".next |> "abc".atEnd) = true`
--|   * `(0 |> "L∃∀N".next |> "L∃∀N".next |> "L∃∀N".next |> "L∃∀N".atEnd) = false`
--|   …
-- skip: byte positions

--| def String.atEnd : String → String.Pos.Raw → Bool
-- total

--| def String.Pos.Raw.get' (s : String) (p : String.Pos.Raw)
--|    (h : ¬String.Pos.Raw.atEnd s p = true) : Char
--|   Returns the character at position `p` of a string. Returns `(default : Char)`, which is `'A'`,
--|   if `p` is not a valid position.
--|
--|   Requires evidence, `h`, that `p` is within bounds instead of performing a run-time bounds
--|   check as in `String.get`.
--|
--|   A typical pattern combines `get'` with a dependent `if`-expression to avoid the overhead of an
--|   …
-- skip: byte positions

--| def String.get' (s : String) (p : String.Pos.Raw) (h : ¬String.Pos.Raw.atEnd s p = true) :
--|    Char
-- total

--| def String.Pos.Raw.next' (s : String) (p : String.Pos.Raw)
--|    (h : ¬String.Pos.Raw.atEnd s p = true) : String.Pos.Raw
--|   Returns the next position in a string after position `p`. The result is unspecified if `p` is
--|   not a valid position.
--|
--|   Requires evidence, `h`, that `p` is within bounds. No run-time bounds check is performed, as
--|   in `String.next`.
--|
--|   A typical pattern combines `String.next'` with a dependent `if`-expression to avoid the
--|   …
-- skip: byte positions

--| def String.next' (s : String) (p : String.Pos.Raw)
--|    (h : ¬String.Pos.Raw.atEnd s p = true) : String.Pos.Raw
-- total

--| def String.firstDiffPos (a b : String) : String.Pos.Raw
--|   Returns the first position where the two strings differ.
--|
--|   If one string is a prefix of the other, then the returned position is the end position of the
--|   shorter string. If the strings are identical, then their end position is returned.
--|
--|   Examples:
--|   * `"tea".firstDiffPos "ten" = ⟨2⟩`
--|   …
-- total

--| def String.firstDiffPos.loop (a b : String) (stopPos i : String.Pos.Raw) : String.Pos.Raw
-- total

--| def String.Pos.Raw.extract : String → String.Pos.Raw → String.Pos.Raw → String
--|   Creates a new string that consists of the region of the input string delimited by the two
--|   positions.
--|
--|   The result is `""` if the start position is greater than or equal to the end position or if
--|   the start position is at the end of the string. If either position is invalid (that is, if
--|   either points at the middle of a multi-byte UTF-8 character) then the result is unspecified.
--|
--|   …
-- skip: byte positions

--| def String.Pos.Raw.extract.go₁ :
--|    List Char → String.Pos.Raw → String.Pos.Raw → String.Pos.Raw → List Char
-- skip: byte positions

--| def String.Pos.Raw.extract.go₂ : List Char → String.Pos.Raw → String.Pos.Raw → List Char
-- skip: byte positions

--| def String.Pos.Raw.offsetOfPosAux (s : String) (pos i : String.Pos.Raw) (offset : Nat) :
--|    Nat
-- skip: byte positions

--| def String.Pos.Raw.offsetOfPos (s : String) (pos : String.Pos.Raw) : Nat
--|   Returns the character index that corresponds to the provided position (i.e. UTF-8 byte index)
--|   in a string.
--|
--|   If the position is at the end of the string, then the string's length in characters is
--|   returned. If the position is invalid due to pointing at the middle of a UTF-8 byte sequence,
--|   then the character index of the next character after the position is returned.
--|
--|   …
-- skip: byte positions

--| def String.offsetOfPos (s : String) (pos : String.Pos.Raw) : Nat
-- total

--| def String.Internal.offsetOfPosImpl (s : String) (pos : String.Pos.Raw) : Nat
-- skip: runtime implementation

--| def String.Pos.Raw.substrEq (s1 : String) (pos1 : String.Pos.Raw) (s2 : String)
--|    (pos2 : String.Pos.Raw) (sz : Nat) : Bool
--|   Checks whether substrings of two strings are equal. Substrings are indicated by their starting
--|   positions and a size in _UTF-8 bytes_. Returns `false` if the indicated substring does not
--|   exist in either string.
--|
--|   This is a legacy function. The recommended alternative is to construct slices representing the
--|   strings to be compared and use the `BEq` instance of `String.Slice`.
-- skip: byte positions

--| def String.substrEq (s1 : String) (pos1 : String.Pos.Raw) (s2 : String)
--|    (pos2 : String.Pos.Raw) (sz : Nat) : Bool
-- total

/-! ## Tags of operations not declared in this module -/
