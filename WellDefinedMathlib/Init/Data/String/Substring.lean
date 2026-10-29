module

public import Init.Data.String.Substring
import all Init.Data.String.Substring
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Iterate
public import WellDefinedMathlib.Init.Data.Order.Ord
public import WellDefinedMathlib.Init.Data.String.Basic
public import WellDefinedMathlib.Init.Data.Vector.Basic

/-!
# Well-definedness tags for `Init.Data.String.Substring`

Mirror of `Init.Data.String.Substring` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.String.Substring`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Substring.Raw.ofSlice (s : String.Slice) : Substring.Raw
--|   Converts a `String.Slice` into a `Substring.Raw`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.toSlice? (s : Substring.Raw) : Option String.Slice
--|   Converts a `Substring.Raw` into a `String.Slice`, returning `none` if the substring is
--|   invalid.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.isEmpty (ss : Substring.Raw) : Bool
--|   Checks whether a substring is empty.
--|
--|   A substring is empty if its start and end positions are the same.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.isEmptyImpl (ss : Substring.Raw) : Bool
-- skip: runtime implementation

--| def Substring.Raw.toString : Substring.Raw → String
--|   {} Copies the region of the underlying string pointed to by a substring into a fresh string.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.toStringImpl : Substring.Raw → String
-- skip: runtime implementation

--| def Substring.Raw.get : Substring.Raw → String.Pos.Raw → Char
--|   Returns the character at the given position in the substring.
--|
--|   The position is relative to the substring, rather than the underlying string, and no bounds
--|   checking is performed with respect to the substring's end position. If the relative position
--|   is not a valid position in the underlying string, the fallback value `(default : Char)`, which
--|   is `'A'`, is returned.  Does not panic.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.getImpl : Substring.Raw → String.Pos.Raw → Char
-- skip: runtime implementation

--| def Substring.Raw.next : Substring.Raw → String.Pos.Raw → String.Pos.Raw
--|   Returns the next position in a substring after the given position. If the position is at the
--|   end of the substring, it is returned unmodified.
--|
--|   Both the input position and the returned position are interpreted relative to the substring's
--|   start position, not the underlying string.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.prev : Substring.Raw → String.Pos.Raw → String.Pos.Raw
--|   Returns the previous position in a substring, just prior to the given position. If the
--|   position is at the beginning of the substring, it is returned unmodified.
--|
--|   Both the input position and the returned position are interpreted relative to the substring's
--|   start position, not the underlying string.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.prevImpl : Substring.Raw → String.Pos.Raw → String.Pos.Raw
-- skip: runtime implementation

--| def Substring.Raw.nextn : Substring.Raw → Nat → String.Pos.Raw → String.Pos.Raw
--|   Returns the position that's the specified number of characters forward from the given position
--|   in a substring. If the end position of the substring is reached, it is returned.
--|
--|   Both the input position and the returned position are interpreted relative to the substring's
--|   start position, not the underlying string.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.prevn : Substring.Raw → Nat → String.Pos.Raw → String.Pos.Raw
--|   Returns the position that's the specified number of characters prior to the given position in
--|   a substring. If the start position of the substring is reached, it is returned.
--|
--|   Both the input position and the returned position are interpreted relative to the substring's
--|   start position, not the underlying string.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.front (s : Substring.Raw) : Char
--|   Returns the first character in the substring.
--|
--|   If the substring is empty, but the substring's start position is a valid position in the
--|   underlying string, then the character at the start position is returned. If the substring's
--|   start position is not a valid position in the string, the fallback value `(default : Char)`,
--|   which is `'A'`, is returned.  Does not panic.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.frontImpl : Substring.Raw → Char
-- skip: runtime implementation

--| def Substring.Raw.posOf (s : Substring.Raw) (c : Char) : String.Pos.Raw
--|   Returns the substring-relative position of the first occurrence of `c` in `s`, or `s.bsize` if
--|   `c` doesn't occur.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.drop : Substring.Raw → Nat → Substring.Raw
--|   Removes the specified number of characters (Unicode code points) from the beginning of a
--|   substring by advancing its start position.
--|
--|   If the substring's end position is reached, the start position is not advanced past it.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.dropImpl : Substring.Raw → Nat → Substring.Raw
-- skip: runtime implementation

--| def Substring.Raw.dropRight : Substring.Raw → Nat → Substring.Raw
--|   Removes the specified number of characters (Unicode code points) from the end of a substring
--|   by moving its end position towards its start position.
--|
--|   If the substring's start position is reached, the end position is not retracted past it.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.take : Substring.Raw → Nat → Substring.Raw
--|   Retains only the specified number of characters (Unicode code points) at the beginning of a
--|   substring, by moving its end position towards its start position.
--|
--|   If the substring's start position is reached, the end position is not retracted past it.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.takeRight : Substring.Raw → Nat → Substring.Raw
--|   Retains only the specified number of characters (Unicode code points) at the end of a
--|   substring, by moving its start position towards its end position.
--|
--|   If the substring's end position is reached, the start position is not advanced past it.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.atEnd : Substring.Raw → String.Pos.Raw → Bool
--|   Checks whether a position in a substring is precisely equal to its ending position.
--|
--|   The position is understood relative to the substring's starting position, rather than the
--|   underlying string's starting position.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.extract :
--|    Substring.Raw → String.Pos.Raw → String.Pos.Raw → Substring.Raw
--|   Returns the region of the substring delimited by the provided start and stop positions, as a
--|   substring. The positions are interpreted with respect to the substring's start position,
--|   rather than the underlying string.
--|
--|   If the resulting substring is empty, then the resulting substring is a substring of the empty
--|   string `""`. Otherwise, the underlying string is that of the input substring with the
--|   beginning and end positions adjusted.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.extractImpl :
--|    Substring.Raw → String.Pos.Raw → String.Pos.Raw → Substring.Raw
-- skip: runtime implementation

--| def Substring.Raw.splitOn (s : Substring.Raw) (sep : String := " ") : List Substring.Raw
--|   Splits a substring `s` on occurrences of the separator string `sep`. The default separator is
--|   `" "`.
--|
--|   When `sep` is empty, the result is `[s]`. When `sep` occurs in overlapping patterns, the first
--|   match is taken. There will always be exactly `n+1` elements in the returned list if there were
--|   `n` non-overlapping matches of `sep` in the string. The separators are not included in the
--|   returned substrings, which are all substrings of `s`'s string.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.foldl.{u} {α : Type u} (f : α → Char → α) (init : α)
--|    (s : Substring.Raw) : α
--|   Folds a function over a substring from the left, accumulating a value starting with `init`.
--|   The accumulated value is combined with each character in order, using `f`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.foldr.{u} {α : Type u} (f : Char → α → α) (init : α)
--|    (s : Substring.Raw) : α
--|   Folds a function over a substring from the right, accumulating a value starting with `init`.
--|   The accumulated value is combined with each character in reverse order, using `f`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.any (s : Substring.Raw) (p : Char → Bool) : Bool
--|   Checks whether the Boolean predicate `p` returns `true` for any character in a substring.
--|
--|   Short-circuits at the first character for which `p` returns `true`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.all (s : Substring.Raw) (p : Char → Bool) : Bool
--|   Checks whether the Boolean predicate `p` returns `true` for every character in a substring.
--|
--|   Short-circuits at the first character for which `p` returns `false`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.allImpl (s : Substring.Raw) (p : Char → Bool) : Bool
-- skip: runtime implementation

--| def Substring.Raw.contains (s : Substring.Raw) (c : Char) : Bool
--|   Checks whether a substring contains the specified character.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.takeWhileAux (s : String) (stopPos : String.Pos.Raw) (p : Char → Bool)
--|    (i : String.Pos.Raw) : String.Pos.Raw
-- skip: raw substrings (byte positions)

--| def Substring.Raw.takeWhile : Substring.Raw → (Char → Bool) → Substring.Raw
--|   Retains only the longest prefix of a substring in which a Boolean predicate returns `true` for
--|   all characters by moving the substring's end position towards its start position.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.takeWhileImpl : Substring.Raw → (Char → Bool) → Substring.Raw
-- skip: runtime implementation

--| def Substring.Raw.dropWhile : Substring.Raw → (Char → Bool) → Substring.Raw
--|   Removes the longest prefix of a substring in which a Boolean predicate returns `true` for all
--|   characters by moving the substring's start position. The start position is moved to the
--|   position of the first character for which the predicate returns `false`, or to the substring's
--|   end position if the predicate always returns `true`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.takeRightWhileAux (s : String) (begPos : String.Pos.Raw)
--|    (p : Char → Bool) (i : String.Pos.Raw) : String.Pos.Raw
-- skip: raw substrings (byte positions)

--| def Substring.Raw.takeRightWhile : Substring.Raw → (Char → Bool) → Substring.Raw
--|   Retains only the longest suffix of a substring in which a Boolean predicate returns `true` for
--|   all characters by moving the substring's start position towards its end position.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.dropRightWhile : Substring.Raw → (Char → Bool) → Substring.Raw
--|   Removes the longest suffix of a substring in which a Boolean predicate returns `true` for all
--|   characters by moving the substring's end position. The end position is moved just after the
--|   position of the last character for which the predicate returns `false`, or to the substring's
--|   start position if the predicate always returns `true`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.trimLeft (s : Substring.Raw) : Substring.Raw
--|   Removes leading whitespace from a substring by moving its start position to the first non-
--|   whitespace character, or to its end position if there is no non-whitespace character.
--|
--|   “Whitespace” is defined as characters for which `Char.isWhitespace` returns `true`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.trimRight (s : Substring.Raw) : Substring.Raw
--|   Removes trailing whitespace from a substring by moving its end position to the last non-
--|   whitespace character, or to its start position if there is no non-whitespace character.
--|
--|   “Whitespace” is defined as characters for which `Char.isWhitespace` returns `true`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.trim : Substring.Raw → Substring.Raw
--|   Removes leading and trailing whitespace from a substring by first moving its start position to
--|   the first non-whitespace character, and then moving its end position to the last non-
--|   whitespace character.
--|
--|   If the substring consists only of whitespace, then the resulting substring's start position is
--|   moved to its end position.
--|
--|   …
-- skip: raw substrings (byte positions)

--| def Substring.Raw.isNat (s : Substring.Raw) : Bool
--|   Checks whether the substring can be interpreted as the decimal representation of a natural
--|   number.
--|
--|   A substring can be interpreted as a decimal natural number if it is not empty and all the
--|   characters in it are digits. Underscores ({lit}`_`) are allowed as digit separators for
--|   readability, but cannot appear at the start, at the end, or consecutively.
--|
--|   Use `Substring.toNat?` to convert such a substring to a natural number.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.toNat? (s : Substring.Raw) : Option Nat
--|   Checks whether the substring can be interpreted as the decimal representation of a natural
--|   number, returning the number if it can.
--|
--|   A substring can be interpreted as a decimal natural number if it is not empty and all the
--|   characters in it are digits. Underscores ({lit}`_`) are allowed as digit separators and are
--|   ignored during parsing.
--|
--|   Use `Substring.isNat` to check whether the substring is such a substring.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.repair : Substring.Raw → Substring.Raw
--|   Given a `Substring`, returns another one which has valid endpoints and represents the same
--|   substring according to `Substring.toString`. (Note, the substring may still be inverted, i.e.
--|   beginning greater than end.)
-- skip: raw substrings (byte positions)

--| def Substring.Raw.beq (ss1 ss2 : Substring.Raw) : Bool
--|   Checks whether two substrings represent equal strings. Usually accessed via the `==` operator.
--|
--|   Two substrings do not need to have the same underlying string or the same start and end
--|   positions; instead, they are equal if they contain the same sequence of characters.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.Internal.beqImpl (ss1 ss2 : Substring.Raw) : Bool
-- skip: runtime implementation

--| instance Substring.Raw.hasBeq : BEq Substring.Raw

--| def Substring.Raw.sameAs (ss1 ss2 : Substring.Raw) : Bool
--|   Checks whether two substrings have the same position and content.
--|
--|   The two substrings do not need to have the same underlying string for this check to succeed.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.commonPrefix (s t : Substring.Raw) : Substring.Raw
--|   Returns the longest common prefix of two substrings.
--|
--|   The returned substring uses the same underlying string as `s`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.commonSuffix (s t : Substring.Raw) : Substring.Raw
--|   Returns the longest common suffix of two substrings.
--|
--|   The returned substring uses the same underlying string as `s`.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.dropPrefix? (s pre : Substring.Raw) : Option Substring.Raw
--|   If `pre` is a prefix of `s`, returns the remainder. Returns `none` otherwise.
--|
--|   The substring `pre` is a prefix of `s` if there exists a `t : Substring` such that `s.toString
--|   = pre.toString ++ t.toString`. If so, the result is the substring of `s` without the prefix.
-- skip: raw substrings (byte positions)

--| def Substring.Raw.dropSuffix? (s suff : Substring.Raw) : Option Substring.Raw
--|   If `suff` is a suffix of `s`, returns the remainder. Returns `none` otherwise.
--|
--|   The substring `suff` is a suffix of `s` if there exists a `t : Substring` such that
--|   `s.toString = t.toString ++ suff.toString`. If so, the result the substring of `s` without the
--|   suffix.
-- skip: raw substrings (byte positions)

--| abbrev Substring : Type
-- total

--| abbrev Substring.bsize : Substring.Raw → Nat
-- total

--| abbrev Substring.toString : Substring.Raw → String
-- total

--| abbrev Substring.isEmpty (ss : Substring.Raw) : Bool
-- total

--| abbrev Substring.next : Substring.Raw → String.Pos.Raw → String.Pos.Raw
-- total

--| abbrev Substring.prev : Substring.Raw → String.Pos.Raw → String.Pos.Raw
-- total

--| abbrev Substring.atEnd : Substring.Raw → String.Pos.Raw → Bool
-- total

--| abbrev Substring.beq (ss1 ss2 : Substring.Raw) : Bool
-- total

/-! ## Tags of operations not declared in this module -/
