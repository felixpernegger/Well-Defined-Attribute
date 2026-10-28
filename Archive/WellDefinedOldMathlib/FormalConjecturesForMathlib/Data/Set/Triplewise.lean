import FormalConjecturesForMathlib.Data.Set.Triplewise
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Data.ENat.Lattice
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Set.Triplewise`

Mirror of `FormalConjecturesForMathlib.Data.Set.Triplewise` (see `Archive/scripts/mirror.py`). The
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
