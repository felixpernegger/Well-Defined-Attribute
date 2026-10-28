import FormalConjecturesForMathlib.Algebra.Group.Indicator
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Hom.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.Notation.Indicator

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Algebra.Group.Indicator`

Mirror of `FormalConjecturesForMathlib.Algebra.Group.Indicator` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Algebra.Group.Indicator`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Set.indicatorOne.{u_1, u_2} {α : Type u_1} {R : Type u_2} [One R] [Zero R]
--|    (A : Set α) : α → R
--|   A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside.
-- total

/-! ## Tags of operations not declared in this module -/
