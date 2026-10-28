import FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
import WellDefinedOldMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedOldMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet`

Mirror of `FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop
--|   A perfect difference set modulo `n` is a set `D` such that the map `(a, b) ↦ a - b` from
--|   `D.offDiag` to `{x : ZMod n | x ≠ 0}` is a bijection.
-- total

/-! ## Tags of operations not declared in this module -/
