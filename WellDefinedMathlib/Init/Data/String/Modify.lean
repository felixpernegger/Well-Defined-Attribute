module

public import Init.Data.String.Modify
import all Init.Data.String.Modify
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Iterate
public import WellDefinedMathlib.Init.Data.Order.Ord
public import WellDefinedMathlib.Init.Data.String.Basic

/-!
# Well-definedness tags for `Init.Data.String.Modify`

Mirror of `Init.Data.String.Modify` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.String.Modify`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def String.Pos.set {s : String} (p : s.Pos) (c : Char) (hp : p ≠ s.endPos) : String
--|   Replaces the character at a specified position in a string with a new character.
--|
--|   If both the replacement character and the replaced character are 7-bit ASCII characters and
--|   the string is not shared, then it is updated in-place and not copied.
--|
--|   Examples:
--|   * `("abc".pos ⟨1⟩ (by decide)).set 'B' (by decide) = "aBc"`
--|   * `("L∃∀N".pos ⟨4⟩ (by decide)).set 'X' (by decide) = "L∃XN"`
-- skip: byte positions

--| def String.Pos.toSetOfLE {s : String} (q p : s.Pos) (c : Char) (hp : p ≠ s.endPos)
--|    (hpq : q ≤ p) : (p.set c hp).Pos
--|   Given a valid position in a string, obtain the corresponding position after setting a
--|   character on that string, provided that the position was before the changed position.
-- skip: byte positions

--| def String.Pos.pastSet {s : String} (p : s.Pos) (c : Char) (hp : p ≠ s.endPos) :
--|    (p.set c hp).Pos
--|   The position just after the position that changed in a `Pos.set` call.
-- skip: byte positions

--| def String.Pos.appendRight {s : String} (p : s.Pos) (t : String) : (s ++ t).Pos
-- skip: byte positions

--| def String.Pos.modify {s : String} (p : s.Pos) (f : Char → Char) (hp : p ≠ s.endPos) :
--|    String
--|   Replaces the character at position `p` in the string `s` with the result of applying `f` to
--|   that character.
--|
--|   If both the replacement character and the replaced character are 7-bit ASCII characters and
--|   the string is not shared, then it is updated in-place and not copied.
--|
--|   Examples:
--|   * `("abc".pos ⟨1⟩ (by decide)).modify Char.toUpper (by decide) = "aBc"`
-- skip: byte positions

--| def String.Pos.toModifyOfLE {s : String} (q p : s.Pos) (f : Char → Char)
--|    (hp : p ≠ s.endPos) (hpq : q ≤ p) : (p.modify f hp).Pos
--|   Given a valid position in a string, obtain the corresponding position after modifying a
--|   character in that string, provided that the position was before the changed position.
-- skip: byte positions

--| def String.Pos.pastModify {s : String} (p : s.Pos) (f : Char → Char) (hp : p ≠ s.endPos) :
--|    (p.modify f hp).Pos
--|   The position just after the position that was modified in a `Pos.modify` call.
-- skip: byte positions

--| def String.Pos.Raw.set : String → String.Pos.Raw → Char → String
--|   Replaces the character at a specified position in a string with a new character. If the
--|   position is invalid, the string is returned unchanged.
--|
--|   If both the replacement character and the replaced character are 7-bit ASCII characters and
--|   the string is not shared, then it is updated in-place and not copied.
--|
--|   This is a legacy function. The recommended alternative is `String.Pos.set`, combined with
--|   …
-- skip: byte positions

--| def String.set : String → String.Pos.Raw → Char → String
-- total

--| def String.Pos.Raw.modify (s : String) (i : String.Pos.Raw) (f : Char → Char) : String
--|   Replaces the character at position `p` in the string `s` with the result of applying `f` to
--|   that character. If `p` is an invalid position, the string is returned unchanged.
--|
--|   If both the replacement character and the replaced character are 7-bit ASCII characters and
--|   the string is not shared, then it is updated in-place and not copied.
--|
--|   This is a legacy function. The recommended alternative is `String.Pos.set`, combined with
--|   …
-- skip: byte positions

--| def String.modify (s : String) (i : String.Pos.Raw) (f : Char → Char) : String
--|   Replaces the character at position `p` in the string `s` with the result of applying `f` to
--|   that character. If `p` is an invalid position, the string is returned unchanged.
--|
--|   If both the replacement character and the replaced character are 7-bit ASCII characters and
--|   the string is not shared, then it is updated in-place and not copied.
--|
--|   This is a legacy function. The recommended alternative is `String.Pos.set`, combined with
--|   …
-- total

--| def String.mapAux (f : Char → Char) (s : String) (p : s.Pos) : String
-- total

--| def String.map (f : Char → Char) (s : String) : String
--|   Applies the function `f` to every character in a string, returning a string that contains the
--|   resulting characters.
--|
--|   Examples:
--|   * `"abc123".map Char.toUpper = "ABC123"`
--|   * `"".map Char.toUpper = ""`
-- total

--| def String.toUpper (s : String) : String
--|   Replaces each character in `s` with the result of applying `Char.toUpper` to it.
--|
--|   `Char.toUpper` has no effect on characters outside of the range `'a'`–`'z'`.
--|
--|   Examples:
--|   * `"orange".toUpper = "ORANGE"`
--|   * `"abc123".toUpper = "ABC123"`
-- total

--| def String.toLower (s : String) : String
--|   Replaces each character in `s` with the result of applying `Char.toLower` to it.
--|
--|   `Char.toLower` has no effect on characters outside of the range `'A'`–`'Z'`.
--|
--|   Examples:
--|   * `"ORANGE".toLower = "orange"`
--|   * `"Orange".toLower = "orange"`
--|   * `"ABc123".toLower = "abc123"`
-- total

--| def String.capitalize (s : String) : String
--|   Replaces the first character in `s` with the result of applying `Char.toUpper` to it. Returns
--|   the empty string if the string is empty.
--|
--|   `Char.toUpper` has no effect on characters outside of the range `'a'`–`'z'`.
--|
--|   Examples:
--|   * `"orange".capitalize = "Orange"`
--|   …
-- total

--| def String.Internal.capitalizeImpl (s : String) : String
-- skip: runtime implementation

--| def String.decapitalize (s : String) : String
--|   Replaces the first character in `s` with the result of applying `Char.toLower` to it. Returns
--|   the empty string if the string is empty.
--|
--|   `Char.toLower` has no effect on characters outside of the range `'A'`–`'Z'`.
--|
--|   Examples:
--|   * `"Orange".decapitalize = "orange"`
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
