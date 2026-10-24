import FormalConjecturesForMathlib.Data.Set.Triplewise
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Max
import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Set.Triplewise`

Mirror of `FormalConjecturesForMathlib.Data.Set.Triplewise` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Set.Triplewise`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Triplewise.{u_1} {α : Type u_1} (r : α → α → α → Prop) : Prop
-- total

--| def Set.Triplewise.{u_1} {α : Type u_1} (s : Set α) (r : α → α → α → Prop) : Prop
--|   The ternary relation `r` holds triplewise on the set `s` if `r x y z` for all *distinct* `x y
--|   z ∈ s`.
-- total

/-! ## Tags of operations not declared in this module -/
