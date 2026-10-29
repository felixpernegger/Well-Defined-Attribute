module

public import Init.Data.Range.Polymorphic.Basic
import all Init.Data.Range.Polymorphic.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Range.Polymorphic.PRange

/-!
# Well-definedness tags for `Init.Data.Range.Polymorphic.Basic`

Mirror of `Init.Data.Range.Polymorphic.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Init.Data.Range.Polymorphic.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Std.Rcc.isEmpty.{u} {α : Type u} [LE α] [DecidableLE α]
--|    [Std.PRange.UpwardEnumerable α] (r : Std.Rcc α) : Bool
--|   Checks whether the range contains any value.
--|
--|   This function returns a meaningful value given `LawfulUpwardEnumerable` and
--|   `LawfulUpwardEnumerableLE` instances.
-- total

--| def Std.Rco.isEmpty.{u} {α : Type u} [LT α] [DecidableLT α]
--|    [Std.PRange.UpwardEnumerable α] (r : Std.Rco α) : Bool
--|   Checks whether the range contains any value.
--|
--|   This function returns a meaningful value given `LawfulUpwardEnumerable` and
--|   `LawfulUpwardEnumerableLT` instances.
-- total

--| def Std.Rci.isEmpty.{u} {α : Type u} [Std.PRange.UpwardEnumerable α] : Std.Rci α → Bool
--|   Checks whether the range contains any value. This function exists for completeness and always
--|   returns false: The closed lower bound is contained in the range, so left-closed right-
--|   unbounded ranges are never empty.
-- total

--| def Std.Roc.isEmpty.{u} {α : Type u} [LT α] [DecidableLT α]
--|    [Std.PRange.UpwardEnumerable α] (r : Std.Roc α) : Bool
--|   Checks whether the range contains any value.
--|
--|   This function returns a meaningful value given `LawfulUpwardEnumerable` and
--|   `LawfulUpwardEnumerableLT` instances.
-- total

--| def Std.Roo.isEmpty.{u} {α : Type u} [LT α] [DecidableLT α]
--|    [Std.PRange.UpwardEnumerable α] (r : Std.Roo α) : Bool
--|   Checks whether the range contains any value.
--|
--|   This function returns a meaningful value given `LawfulUpwardEnumerable` and
--|   `LawfulUpwardEnumerableLT` instances.
-- total

--| def Std.Roi.isEmpty.{u} {α : Type u} [Std.PRange.UpwardEnumerable α] (r : Std.Roi α) :
--|    Bool
--|   Checks whether the range contains any value.
--|
--|   This function returns a meaningful value given a `LawfulUpwardEnumerable` instance.
-- total

--| def Std.Ric.isEmpty.{u} {α : Type u} [Std.PRange.UpwardEnumerable α] : Std.Ric α → Bool
--|   Checks whether the range contains any value. This function exists for completeness and always
--|   returns false: The closed upper bound is contained in the range, so left-unbounded right-
--|   closed ranges are never empty.
-- total

--| def Std.Rio.isEmpty.{u} {α : Type u} [LT α] [DecidableLT α]
--|    [Std.PRange.UpwardEnumerable α] [Std.PRange.Least? α] (r : Std.Rio α) : Bool
--|   Checks whether the range contains any value.
--|
--|   This function returns a meaningful value given `LawfulUpwardEnumerable`,
--|   `LawfulUpwardEnumerableLT` and `LawfulUpwardEnumerableLeast?` instances.
-- total

--| def Std.Rii.isEmpty.{u} {α : Type u} [Std.PRange.Least? α] : Std.Rii α → Bool
--|   Checks whether the range contains any value.
--|
--|   This function returns a meaningful value given `LawfulUpwardEnumerable` and
--|   `LawfulUpwardEnumerableLeast?` instances.
-- total

/-! ## Tags of operations not declared in this module -/
