import FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Group.Unbundled.Abs
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet`

Mirror of `FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet` (see
`old/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop
--|   A perfect difference set modulo `n` is a set `D` such that the map `(a, b) ↦ a - b` from
--|   `D.offDiag` to `{x : ZMod n | x ≠ 0}` is a bijection.
-- total

/-! ## Tags of operations not declared in this module -/
