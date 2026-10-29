module

public import Init.Data.Order.Ord
import all Init.Data.Order.Ord
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.DecidableEq
public import WellDefinedMathlib.Init.Data.Ord.Basic

/-!
# Well-definedness tags for `Init.Data.Order.Ord`

Mirror of `Init.Data.Order.Ord` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Order.Ord`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev Std.ReflOrd.{u} (α : Type u) [Ord α] : Prop
--|   A typeclass for ordered types for which `compare a a = .eq` for all `a`.
-- total

--| abbrev Std.OrientedOrd.{u} (α : Type u) [Ord α] : Prop
--|   A typeclass for types with an oriented comparison function: flipping the arguments amounts to
--|   applying `Ordering.swap` to the return value.
-- total

--| abbrev Std.TransOrd.{u} (α : Type u) [Ord α] : Prop
--|   A typeclass for types with a transitive ordering function.
-- total

--| abbrev Std.LawfulEqOrd.{u} (α : Type u) [Ord α] : Prop
--|   A typeclass for types with a comparison function that satisfies `compare a b = .eq` if and
--|   only if the logical equality `a = b` holds.
--|
--|   This typeclass distinguishes itself from `LawfulBEqOrd` by using logical equality (`=`)
--|   instead of boolean equality (`==`).
-- total

--| abbrev Std.LawfulBEqOrd.{u} (α : Type u) [BEq α] [Ord α] : Prop
--|   A typeclass for types with a comparison function that satisfies `compare a b = .eq` if and
--|   only if the boolean equality `a == b` holds.
--|
--|   This typeclass distinguishes itself from `LawfulEqOrd` by using boolean equality (`==`)
--|   instead of logical equality (`=`).
-- total

/-! ## Tags of operations not declared in this module -/
