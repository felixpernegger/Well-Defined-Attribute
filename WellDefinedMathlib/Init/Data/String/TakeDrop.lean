module

public import Init.Data.String.TakeDrop
import all Init.Data.String.TakeDrop
public import WellDefined
public import WellDefinedMathlib.Init.Data.String.Substring

/-!
# Well-definedness tags for `Init.Data.String.TakeDrop`

Mirror of `Init.Data.String.TakeDrop` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.String.TakeDrop`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def String.drop (s : String) (n : Nat) : String.Slice
--|   Returns a `String.Slice` obtained by removing the specified number of characters \(Unicode
--|   code points\) from the start of the string.
--|
--|   If `n` is greater than `s.toList.length`, returns an empty slice.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|   …
-- total

--| def String.Internal.dropImpl (s : String) (n : Nat) : String
-- skip: runtime implementation

--| def String.dropEnd (s : String) (n : Nat) : String.Slice
--|   Returns a `String.Slice` obtained by removing the specified number of characters \(Unicode
--|   code points\) from the end of the string.
--|
--|   If `n` is greater than `s.toList.length`, returns an empty slice.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|   …
-- total

--| def String.Slice.dropRight (s : String.Slice) (n : Nat) : String.Slice
-- skip: string slices (byte positions)

--| def String.Internal.dropRightImpl (s : String) (n : Nat) : String
-- skip: runtime implementation

--| def String.take (s : String) (n : Nat) : String.Slice
--|   Returns a `String.Slice` that contains the first `n` characters \(Unicode code points\) of
--|   `s`.
--|
--|   If `n` is greater than `s.toList.length`, returns `s.toSlice`.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|   …
-- total

--| def String.takeEnd (s : String) (n : Nat) : String.Slice
--|   Returns a `String.Slice` that contains the last `n` characters \(Unicode code points\) of `s`.
--|
--|   If `n` is greater than `s.toList.length`, returns `s.toSlice`.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   …
-- total

--| def String.Slice.takeRight (s : String.Slice) (n : Nat) : String.Slice
-- skip: string slices (byte positions)

--| def String.takeWhile {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : String.Slice
--|   Creates a string slice that contains the longest prefix of `s` in which `pat` matched
--|   \(potentially repeatedly\).
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   This function is generic over all currently supported patterns.
--|   …
-- total

--| def String.dropWhile {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : String.Slice
--|   Creates a string slice by removing the longest prefix from `s` in which `pat` matched
--|   \(potentially repeatedly\).
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   This function is generic over all currently supported patterns.
--|   …
-- total

--| def String.takeEndWhile {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : String.Slice
--|   Creates a string slice that contains the longest suffix of `s` in which `pat` matched
--|   \(potentially repeatedly\).
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   This function is generic over all currently supported patterns.
--|   …
-- total

--| def String.dropEndWhile {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : String.Slice
--|   Creates a new string by removing the longest suffix from `s` in which `pat` matches
--|   \(potentially repeatedly\).
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   This function is generic over all currently supported patterns.
--|   …
-- total

--| def String.skipPrefix? {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : Option s.Pos
--|   If `pat` matches a prefix of `s`, returns the position at the start of the remainder. Returns
--|   `none` otherwise.
--|
--|   This function is generic over all currently supported patterns.
-- total

--| def String.skipPrefixWhile {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : s.Pos
--|   Returns the position after the longest prefix of `s` for which `pat` matches \(potentially
--|   repeatedly\).
-- total

--| def String.all {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : Bool
--|   Checks whether a string only consists of matches of the pattern `pat`.
--|
--|   Short-circuits at the first pattern mis-match.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|   …
-- total

--| def String.revAll {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : Bool
--|   Checks whether a string only consists of matches of the pattern `pat`, starting from the back
--|   of the string.
--|
--|   Short-circuits at the first pattern mis-match.
--|
--|   This function is generic over all currently supported patterns.
--|
--|   …
-- total

--| def String.Pos.skip? {ρ : Type} {s : String} (pos : s.Pos) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : Option s.Pos
--|   If `pat` matches at `pos`, returns the position after the end of the match. Returns `none`
--|   otherwise.
--|
--|   This function is generic over all currently supported patterns.
-- skip: byte positions

--| def String.Pos.skipWhile {ρ : Type} {s : String} (pos : s.Pos) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : s.Pos
--|   Advances `pos` as long as `pat` matches.
-- skip: byte positions

--| def String.startsWith {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : Bool
--|   Checks whether the first string \(`s`\) begins with the pattern \(`pat`\).
--|
--|   `String.isPrefixOf` is a version that takes the potential prefix before the string.
--|
--|   Examples:
--|
--|   * `"red green blue".startsWith "red" = true`
--|   …
-- total

--| def String.isPrefixOf (p s : String) : Bool
--|   Checks whether the second string \(`s`\) begins with a prefix \(`p`\).
--|
--|   This function is generic over all currently supported patterns.
--|
--|   `String.startsWith` is a version that takes the potential prefix after the string.
--|
--|   Examples:
--|   …
-- total

--| def String.Internal.isPrefixOfImpl (p s : String) : Bool
-- skip: runtime implementation

--| def String.endsWith {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : Bool
--|   Checks whether the string \(`s`\) ends with the pattern \(`pat`\).
--|
--|   This function is generic over all currently supported patterns.
--|
--|   Examples:
--|
--|   * `"red green blue".endsWith "blue" = true`
--|   …
-- total

--| def String.skipSuffix? {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : Option s.Pos
--|   If `pat` matches a suffix of `s`, returns the position at the beginning of the suffix. Returns
--|   `none` otherwise.
--|
--|   This function is generic over all currently supported patterns.
-- total

--| def String.skipSuffixWhile {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : s.Pos
--|   Returns the position at the start of the longest suffix of `s` for which `pat` matches
--|   \(potentially repeatedly\).
-- total

--| def String.Pos.revSkip? {ρ : Type} {s : String} (pos : s.Pos) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : Option s.Pos
--|   If `pat` matches at `pos`, returns the position after the end of the match. Returns `none`
--|   otherwise.
--|
--|   This function is generic over all currently supported patterns.
-- skip: byte positions

--| def String.Pos.revSkipWhile {ρ : Type} {s : String} (pos : s.Pos) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : s.Pos
--|   Rewinds `pos` as long as `pat` matches.
-- skip: byte positions

--| def String.trimAsciiEnd (s : String) : String.Slice
--|   Removes trailing whitespace from a string by returning a slice whose end position is the last
--|   non-whitespace character, or the start position if there is no non-whitespace character.
--|
--|   “Whitespace” is defined as characters for which `Char.isWhitespace` returns `true`.
--|
--|   Examples:
--|
--|   …
-- total

--| def String.Slice.trimRight (s : String.Slice) : String.Slice
-- skip: string slices (byte positions)

--| def String.trimAsciiStart (s : String) : String.Slice
--|   Removes leading whitespace from a string by returning a slice whose start position is the
--|   first non-whitespace character, or the end position if there is no non-whitespace character.
--|
--|   “Whitespace” is defined as characters for which `Char.isWhitespace` returns `true`.
--|
--|   Examples:
--|
--|   …
-- total

--| def String.Slice.trimLeft (s : String.Slice) : String.Slice
-- skip: string slices (byte positions)

--| def String.trimAscii (s : String) : String.Slice
--|   Removes leading and trailing whitespace from a string.
--|
--|   “Whitespace” is defined as characters for which `Char.isWhitespace` returns `true`.
--|
--|   Examples:
--|
--|   * `"abc".trimAscii == "abc".toSlice`
--|   …
-- total

--| def String.Slice.trim (s : String.Slice) : String.Slice
-- skip: string slices (byte positions)

--| def String.Internal.trimImpl (s : String) : String
-- skip: runtime implementation

--| def String.Pos.Raw.nextWhile (s : String) (p : Char → Bool) (i : String.Pos.Raw) :
--|    String.Pos.Raw
--|   Repeatedly increments a position in a string, as if by `String.Pos.Raw.next`, while the
--|   predicate `p` returns `true` for the character at the position. Stops incrementing at the end
--|   of the string or when `p` returns `false` for the current character.
--|
--|   Examples:
--|
--|   * `let s := "   a  "; ((0 : Pos.Raw).nextWhile s Char.isWhitespace).get s = 'a'`
--|   …
-- skip: byte positions

--| abbrev String.nextWhile (s : String) (p : Char → Bool) (i : String.Pos.Raw) : String.Pos.Raw
-- total

--| def String.Internal.nextWhileImpl (s : String) (p : Char → Bool) (i : String.Pos.Raw) :
--|    String.Pos.Raw
-- skip: runtime implementation

--| def String.Pos.Raw.nextUntil (s : String) (p : Char → Bool) (i : String.Pos.Raw) :
--|    String.Pos.Raw
--|   Repeatedly increments a position in a string, as if by `String.Pos.Raw.next`, while the
--|   predicate `p` returns `false` for the character at the position. Stops incrementing at the end
--|   of the string or when `p` returns `true` for the current character.
--|
--|   Examples:
--|
--|   * `let s := "   a  "; (Pos.Raw.nextUntil s Char.isWhitespace 0).get s = ' '`
--|   …
-- skip: byte positions

--| def String.nextUntil (s : String) (p : Char → Bool) (i : String.Pos.Raw) : String.Pos.Raw
-- total

--| def String.dropPrefix? {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : Option String.Slice
--|   If `pat` matches a prefix of `s`, returns the remainder. Returns `none` otherwise.
--|
--|   Use `String.dropPrefix` to return the slice unchanged when `pat` does not match a prefix.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   …
-- total

--| def String.dropSuffix? {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : Option String.Slice
--|   If `pat` matches a suffix of `s`, returns the remainder. Returns `none` otherwise.
--|
--|   Use `String.dropSuffix` to return the slice unchanged when `pat` does not match a suffix.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   …
-- total

--| def String.dropPrefix {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.ForwardPattern pat] : String.Slice
--|   If `pat` matches a prefix of `s`, returns the remainder. Returns `s` unmodified otherwise.
--|
--|   Use `String.dropPrefix?` to return `none` when `pat` does not match a prefix.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   …
-- total

--| def String.stripPrefix (s pre : String) : String
-- total

--| def String.dropSuffix {ρ : Type} (s : String) (pat : ρ)
--|    [String.Slice.Pattern.BackwardPattern pat] : String.Slice
--|   If `pat` matches a suffix of `s`, returns the remainder. Returns `s` unmodified otherwise.
--|
--|   Use `String.dropSuffix?` to return `none` when `pat` does not match a prefix.
--|
--|   This is a cheap operation because it does not allocate a new string to hold the result. To
--|   convert the result into a string, use `String.Slice.copy`.
--|
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
