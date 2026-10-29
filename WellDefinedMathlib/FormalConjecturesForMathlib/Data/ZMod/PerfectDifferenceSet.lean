module

public import FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet
import all FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet`

Mirror of `FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop
--|   A perfect difference set modulo `n` is a set `D` such that the map `(a, b) ↦ a - b` from
--|   `D.offDiag` to `{x : ZMod n | x ≠ 0}` is a bijection.
-- total

/-! ## Tags of operations not declared in this module -/
