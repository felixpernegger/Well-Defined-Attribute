module

public import Init.Data.String.Bootstrap
import all Init.Data.String.Bootstrap
public import WellDefined
public import WellDefinedMathlib.Init.Data.Char.Basic
public import WellDefinedMathlib.Init.Data.List.Basic

/-!
# Well-definedness tags for `Init.Data.String.Bootstrap`

Mirror of `Init.Data.String.Bootstrap` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.String.Bootstrap`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance String.instOfNatRaw : OfNat String.Pos.Raw 0

--| def String.push : String → Char → String
--|   Adds a character to the end of a string.
--|
--|   The internal implementation uses dynamic arrays and will perform destructive updates if the
--|   string is not shared.
--|
--|   Examples:
--|   * `"abc".push 'd' = "abcd"`
--|   * `"".push 'a' = "a"`
-- total

--| def String.singleton (c : Char) : String
--|   Returns a new string that contains only the character `c`.
--|
--|   Because strings are encoded in UTF-8, the resulting string may take multiple bytes.
--|
--|   Examples:
--|   * `String.singleton 'L' = "L"`
--|   * `String.singleton ' ' = " "`
--|   …
-- total

--| opaque String.Internal.posOf (s : String) (c : Char) : String.Pos.Raw
-- skip: runtime implementation

--| opaque String.Internal.offsetOfPos (s : String) (pos : String.Pos.Raw) : Nat
-- skip: runtime implementation

--| opaque String.Internal.extract : String → String.Pos.Raw → String.Pos.Raw → String
-- skip: runtime implementation

--| opaque String.Internal.length : String → Nat
-- skip: runtime implementation

--| opaque String.Internal.pushn (s : String) (c : Char) (n : Nat) : String
-- skip: runtime implementation

--| opaque String.Internal.append : String → String → String
-- skip: runtime implementation

--| opaque String.Internal.next (s : String) (p : String.Pos.Raw) : String.Pos.Raw
-- skip: runtime implementation

--| opaque String.Internal.isEmpty (s : String) : Bool
-- skip: runtime implementation

--| opaque String.Internal.foldl (f : String → Char → String) (init s : String) : String
-- skip: runtime implementation

--| opaque String.Internal.isPrefixOf (p s : String) : Bool
-- skip: runtime implementation

--| opaque String.Internal.any (s : String) (p : Char → Bool) : Bool
-- skip: runtime implementation

--| opaque String.Internal.contains (s : String) (c : Char) : Bool
-- skip: runtime implementation

--| opaque String.Internal.get (s : String) (p : String.Pos.Raw) : Char
-- skip: runtime implementation

--| opaque String.Internal.capitalize (s : String) : String
-- skip: runtime implementation

--| opaque String.Internal.atEnd : String → String.Pos.Raw → Bool
-- skip: runtime implementation

--| opaque String.Internal.nextWhile (s : String) (p : Char → Bool) (i : String.Pos.Raw) :
--|    String.Pos.Raw
-- skip: runtime implementation

--| opaque String.Internal.trim (s : String) : String
-- skip: runtime implementation

--| opaque String.Internal.intercalate (s : String) : List String → String
-- skip: runtime implementation

--| opaque String.Internal.front (s : String) : Char
-- skip: runtime implementation

--| opaque String.Internal.drop (s : String) (n : Nat) : String
-- skip: runtime implementation

--| opaque String.Internal.dropRight (s : String) (n : Nat) : String
-- skip: runtime implementation

--| opaque String.Internal.getUTF8Byte (s : String) (n : Nat) (h : n < s.utf8ByteSize) : UInt8
-- skip: runtime implementation

--| opaque String.Internal.ugetUTF8Byte (s : String) (n : USize) (h : n.toNat < s.utf8ByteSize) :
--|    UInt8
--|   Variant of `getUTF8Byte` that takes the byte index as a `USize`, which avoids `Nat` boxing in
--|   tight loops over the bytes of a string.
-- skip: runtime implementation

--| def String.mk (data : List Char) : String
-- total

--| def List.asString (s : List Char) : String
--|   Creates a string that contains the characters in a list, in order.
--|
--|   Examples:
--|   * `['L', '∃', '∀', 'N'].asString = "L∃∀N"`
--|   * `[].asString = ""`
--|   * `['a', 'a', 'a'].asString = "aaa"`
-- total

--| opaque Substring.Raw.Internal.toString : Substring.Raw → String
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.drop : Substring.Raw → Nat → Substring.Raw
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.front (s : Substring.Raw) : Char
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.takeWhile : Substring.Raw → (Char → Bool) → Substring.Raw
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.extract :
--|    Substring.Raw → String.Pos.Raw → String.Pos.Raw → Substring.Raw
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.all (s : Substring.Raw) (p : Char → Bool) : Bool
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.beq (ss1 ss2 : Substring.Raw) : Bool
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.isEmpty (ss : Substring.Raw) : Bool
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.get : Substring.Raw → String.Pos.Raw → Char
-- skip: raw substrings (byte positions)

--| opaque Substring.Raw.Internal.prev : Substring.Raw → String.Pos.Raw → String.Pos.Raw
-- skip: raw substrings (byte positions)

--| opaque String.Pos.Raw.Internal.sub : String.Pos.Raw → String.Pos.Raw → String.Pos.Raw
-- skip: byte positions

--| opaque String.Pos.Raw.Internal.min (p₁ p₂ : String.Pos.Raw) : String.Pos.Raw
-- skip: byte positions

--| def Char.toString (c : Char) : String
--|   Constructs a singleton string that contains only the provided character.
--|
--|   Examples:
--|   * `'L'.toString = "L"`
--|   * `'"'.toString = "\""`
-- total

/-! ## Tags of operations not declared in this module -/
