module

public import Init.Data.String.Defs
import all Init.Data.String.Defs
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Lemmas

/-!
# Well-definedness tags for `Init.Data.String.Defs`

Mirror of `Init.Data.String.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.String.Defs`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def String.fromUTF8 (a : ByteArray) (h : a.IsValidUTF8) : String
--|   Decodes an array of bytes that encode a string as [UTF-8](https://en.wikipedia.org/wiki/UTF-8)
--|   into the corresponding string.
-- total

--| def String.toUTF8 (a : String) : ByteArray
--|   Encodes a string in UTF-8 as an array of bytes.
-- total

--| def String.append (s : String) (t : String) : String
--|   Appends two strings. Usually accessed via the `++` operator.
--|
--|   The internal implementation will perform destructive updates if the string is not shared.
--|
--|   Examples:
--|   * `"abc".append "def" = "abcdef"`
--|   * `"abc" ++ "def" = "abcdef"`
--|   * `"" ++ "" = ""`
-- total

--| instance instAppendString : Append String

--| def String.markLinear (s : String) : String
--|   Marks a string as linear, which is a no-op logically.
--|
--|   At runtime the string is first made unique, copying it if the reference is not already unique,
--|   and then marked. If the environment variable `LEAN_ABORT_ON_NONLINEAR` is set, every non-
--|   linear use from that point on causes a panic instead of a silent copy.
--|
--|   To debug where the non-linearity is coming from you can set a breakpoint on
--|   `lean_internal_panic`.
-- skip: runtime (no-op logically)

--| def String.propagateMark (s : String) (t : String) : String
--|   Returns `t`, propagating the linearity marker of `s` onto it. This is a no-op logically.
--|
--|   See also `String.markLinear`.
-- skip: runtime (no-op logically)

--| def String.rawStartPos (_s : String) : String.Pos.Raw
--|   The start position of the string, as a `String.Pos.Raw.`
-- total

--| def String.pushn (s : String) (c : Char) (n : Nat) : String
--|   Adds multiple repetitions of a character to the end of a string.
--|
--|   Returns `s`, with `n` repetitions of `c` at the end. Internally, the implementation repeatedly
--|   calls `String.push`, so the string is modified in-place if there is a unique reference to it.
--|
--|   Examples:
--|   * `"indeed".pushn '!' 2 = "indeed!!"`
--|   …
-- total

--| def String.Internal.pushnImpl (s : String) (c : Char) (n : Nat) : String
-- skip: runtime implementation

--| def String.isEmpty (s : String) : Bool
--|   Checks whether a string is empty.
--|
--|   Empty strings are equal to `""` and have length and end position `0`.
--|
--|   Examples:
--|   * `"".isEmpty = true`
--|   * `"empty".isEmpty = false`
--|   * `" ".isEmpty = false`
-- total

--| def String.Internal.isEmptyImpl (s : String) : Bool
-- skip: runtime implementation

--| def String.join (l : List String) : String
--|   Appends all the strings in a list of strings, in order.
--|
--|   Use `String.intercalate` to place a separator string between the strings in a list.
--|
--|   Examples:
--|   * `String.join ["gr", "ee", "n"] = "green"`
--|   * `String.join ["b", "", "l", "", "ue"] = "blue"`
--|   * `String.join [] = ""`
-- total

--| def String.intercalate (s : String) : List String → String
--|   Appends the strings in a list of strings, placing the separator `s` between each pair.
--|
--|   Examples:
--|   * `", ".intercalate ["red", "green", "blue"] = "red, green, blue"`
--|   * `" and ".intercalate ["tea", "coffee"] = "tea and coffee"`
--|   * `" | ".intercalate ["M", "", "N"] = "M |  | N"`
-- total

--| def String.Internal.intercalateImpl (s : String) : List String → String
-- skip: runtime implementation

--| def String.instDecidableEqPos.decEq {s✝ : String} (x✝ x✝¹ : s✝.Pos) : Decidable (x✝ = x✝¹)
-- total

--| def String.startPos (s : String) : s.Pos
--|   The start position of `s`, as an `s.Pos`.
-- total

--| def String.endPos (s : String) : s.Pos
--|   The past-the-end position of `s`, as an `s.Pos`.
-- total

--| instance String.instLEPos {s : String} : LE s.Pos

--| instance String.instLTPos {s : String} : LT s.Pos

--| def String.toSlice (s : String) : String.Slice
--|   Returns a slice that contains the entire string.
-- total

--| instance String.instCoeSlice : Coe String String.Slice

--| def String.Slice.utf8ByteSize (s : String.Slice) : Nat
--|   The number of bytes of the UTF-8 encoding of the string slice.
-- skip: string slices (byte positions)

--| instance String.instHAddRawSlice : HAdd String.Pos.Raw String.Slice String.Pos.Raw

--| instance String.instHAddSliceRaw : HAdd String.Slice String.Pos.Raw String.Pos.Raw

--| instance String.instHSubRawSlice : HSub String.Pos.Raw String.Slice String.Pos.Raw

--| def String.Slice.rawEndPos (s : String.Slice) : String.Pos.Raw
--|   The end position of a slice, as a `Pos.Raw`.
-- skip: string slices (byte positions)

--| def String.Slice.getUTF8Byte (s : String.Slice) (p : String.Pos.Raw)
--|    (h : p < s.rawEndPos) : UInt8
--|   Accesses the indicated byte in the UTF-8 encoding of a string slice.
--|
--|   At runtime, this function is implemented by efficient, constant-time code.
-- skip: string slices (byte positions)

--| def String.Slice.getUTF8Byte! (s : String.Slice) (p : String.Pos.Raw) : UInt8
--|   Accesses the indicated byte in the UTF-8 encoding of the string slice, or panics if the
--|   position is out-of-bounds.
-- skip: string slices (byte positions)

--| def String.Slice.instDecidableEqPos.decEq {s✝ : String.Slice} (x✝ x✝¹ : s✝.Pos) :
--|    Decidable (x✝ = x✝¹)
-- skip: string slices (byte positions)

--| def String.Slice.startPos (s : String.Slice) : s.Pos
--|   The start position of `s`, as an `s.Pos`.
-- skip: string slices (byte positions)

--| def String.Slice.endPos (s : String.Slice) : s.Pos
--|   The past-the-end position of `s`, as an `s.Pos`.
-- skip: string slices (byte positions)

--| instance String.instLEPos_1 {s : String.Slice} : LE s.Pos

--| instance String.instLTPos_1 {s : String.Slice} : LT s.Pos

--| abbrev String.Pos.IsAtEnd {s : String} (pos : s.Pos) : Prop
--|   `pos.IsAtEnd` is just shorthand for `pos = s.endPos` that is easier to write if `s` is long.
-- skip: byte positions

--| abbrev String.Slice.Pos.IsAtEnd {s : String.Slice} (pos : s.Pos) : Prop
--|   `pos.IsAtEnd` is just shorthand for `pos = s.endPos` that is easier to write if `s` is long.
-- skip: string slices (byte positions)

--| def String.Slice.Pos.byte {s : String.Slice} (pos : s.Pos) (h : pos ≠ s.endPos) : UInt8
--|   Returns the byte at a position in a slice that is not the end position.
-- skip: string slices (byte positions)

--| def String.Slice.isEmpty (s : String.Slice) : Bool
--|   Checks whether a slice is empty.
--|
--|   Empty slices have {name}`utf8ByteSize` {lean}`0`.
--|
--|   Examples:
--|   * {lean}`"".toSlice.isEmpty = true`
--|   * {lean}`" ".toSlice.isEmpty = false`
-- skip: string slices (byte positions)

--| def String.toSubstring (s : String) : Substring.Raw
-- total

--| def String.toSubstring' (s : String) : Substring.Raw
-- total

--| abbrev String.ValidPos (s : String) : Type
-- total

--| abbrev String.startValidPos (s : String) : s.Pos
-- total

--| abbrev String.endValidPos (s : String) : s.Pos
-- total

--| abbrev String.bytes (s : String) : ByteArray
-- total

--| def String.lengthAssumingAscii (s : String) : Nat
--|   Returns the length of the string `s`, assuming the string is comprised only of ASCII
--|   characters.
--|
--|   This is implemented as a synonym for `s.utf8ByteSize`, which takes constant time.
-- total

/-! ## Tags of operations not declared in this module -/
