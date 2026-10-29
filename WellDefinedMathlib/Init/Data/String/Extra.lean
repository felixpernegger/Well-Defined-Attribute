module

public import Init.Data.String.Extra
import all Init.Data.String.Extra
public import WellDefined
public import WellDefinedMathlib.Init.Data.String.Length
public import WellDefinedMathlib.Init.Data.String.Search

/-!
# Well-definedness tags for `Init.Data.String.Extra`

Mirror of `Init.Data.String.Extra` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.String.Extra`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev String.utf8DecodeChar? (a : ByteArray) (i : Nat) : Option Char
-- skip: UTF-8 bytes

--| abbrev String.validateUTF8 (a : ByteArray) : Bool
--|   Checks whether an array of bytes is a valid UTF-8 encoding of a string.
-- skip: UTF-8 bytes

--| def String.removeLeadingSpaces (s : String) : String
--|   Consistently de-indents the lines in a string, removing the same amount of leading whitespace
--|   from each line such that the least-indented line has no leading whitespace.
--|
--|   The number of leading whitespace characters to remove from each line is determined by counting
--|   the number of leading space (`' '`) and tab (`'\t'`) characters on lines after the first line
--|   that also contain non-whitespace characters. No distinction is made between tab and space
--|   characters; both count equally.
--|   …
-- total

--| def String.crlfToLf (text : String) : String
--|   Replaces each `\r\n` with `\n` to normalize line endings, but does not validate that there are
--|   no isolated `\r` characters.
--|
--|   This is an optimized version of `String.replace text "\r\n" "\n"`.
-- total

/-! ## Tags of operations not declared in this module -/
