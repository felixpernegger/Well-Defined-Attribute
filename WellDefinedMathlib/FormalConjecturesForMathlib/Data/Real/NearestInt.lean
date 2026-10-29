module

public import FormalConjecturesForMathlib.Data.Real.NearestInt
import all FormalConjecturesForMathlib.Data.Real.NearestInt
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Real.NearestInt`

Mirror of `FormalConjecturesForMathlib.Data.Real.NearestInt` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Real.NearestInt`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def distToNearestInt (x : ℝ) : ℝ
--|   The distance from a real number to the nearest integer.
-- The rounding of ties does not change the distance.
-- total

/-! ## Tags of operations not declared in this module -/
