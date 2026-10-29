module

public import Init.Data.Char.Basic
import all Init.Data.Char.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Basic

/-!
# Well-definedness tags for `Init.Data.Char.Basic`

Mirror of `Init.Data.Char.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Char.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def isValidChar (n : UInt32) : Prop
--|   Determines if the given integer is a valid [Unicode scalar
--|   value](https://www.unicode.org/glossary/#unicode_scalar_value).
--|
--|   Note that values in `[0xd800, 0xdfff]` are reserved for [UTF-16 surrogate
--|   pairs](https://en.wikipedia.org/wiki/Universal_Character_Set_characters#Surrogates).
-- total

--| def Char.lt (a b : Char) : Prop
--|   One character is less than another if its code point is strictly less than the other's.
-- total

--| def Char.le (a b : Char) : Prop
--|   One character is less than or equal to another if its code point is less than or equal to the
--|   other's.
-- total

--| instance Char.instLT : LT Char

--| instance Char.instLE : LE Char

--| abbrev Char.isValidCharNat (n : Nat) : Prop
--|   True for natural numbers that are valid [Unicode scalar
--|   values](https://www.unicode.org/glossary/#unicode_scalar_value).
-- total

--| def Char.toNat (c : Char) : Nat
--|   The character's Unicode code point as a `Nat`.
-- total

--| def Char.toUInt8 (c : Char) : UInt8
--|   Converts a character into a `UInt8` that contains its code point.
--|
--|   If the code point is larger than 255, it is truncated (reduced modulo 256).
-- skip: machine numbers (reduction modulo 256 is the specification)

--| def Char.ofUInt8 (n : UInt8) : Char
--|   Converts an 8-bit unsigned integer into a character.
--|
--|   The integer's value is interpreted as a Unicode code point.
-- total

--| def Char.isWhitespace (c : Char) : Bool
--|   Returns `true` if the character is a space `(' ', U+0020)`, a tab `('\t', U+0009)`, a carriage
--|   return `('\r', U+000D)`, or a newline `('\n', U+000A)`.
-- total

--| def Char.isUpper (c : Char) : Bool
--|   Returns `true` if the character is a uppercase ASCII letter.
--|
--|   The uppercase ASCII letters are the following: `ABCDEFGHIJKLMNOPQRSTUVWXYZ`.
-- total

--| def Char.isLower (c : Char) : Bool
--|   Returns `true` if the character is a lowercase ASCII letter.
--|
--|   The lowercase ASCII letters are the following: `abcdefghijklmnopqrstuvwxyz`.
-- total

--| def Char.isAlpha (c : Char) : Bool
--|   Returns `true` if the character is an ASCII letter.
--|
--|   The ASCII letters are the following: `ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz`.
-- total

--| def Char.isDigit (c : Char) : Bool
--|   Returns `true` if the character is an ASCII digit.
--|
--|   The ASCII digits are the following: `0123456789`.
-- total

--| def Char.isHexDigit (c : Char) : Bool
--|   Returns `true` if the character is an ASCII hexadecimal digit.
--|
--|   The ASCII hexadecimal digits are the following: `0123456789abcdefABCDEF`.
-- total

--| def Char.isAlphanum (c : Char) : Bool
--|   Returns `true` if the character is an ASCII letter or digit.
--|
--|   The ASCII letters are the following: `ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz`.
--|   The ASCII digits are the following: `0123456789`.
-- total

--| def Char.toLower (c : Char) : Char
--|   Converts an uppercase ASCII letter to the corresponding lowercase letter. Letters outside the
--|   ASCII alphabet are returned unchanged.
--|
--|   The uppercase ASCII letters are the following: `ABCDEFGHIJKLMNOPQRSTUVWXYZ`.
-- total

--| def Char.toUpper (c : Char) : Char
--|   Converts a lowercase ASCII letter to the corresponding uppercase letter. Letters outside the
--|   ASCII alphabet are returned unchanged.
--|
--|   The lowercase ASCII letters are the following: `abcdefghijklmnopqrstuvwxyz`.
-- total

/-! ## Tags of operations not declared in this module -/
