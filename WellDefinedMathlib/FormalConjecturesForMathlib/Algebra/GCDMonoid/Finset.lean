module

public import FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset
import all FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset
public import WellDefinedMathlib.Mathlib.Order.Interval.Finset.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset`

Mirror of `FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.lcmInterval.{u_1} {α : Type u_1} [CommSemiring α] [NormalizedGCDMonoid α]
--|    [Preorder α] [LocallyFiniteOrder α] (n k : α) : α
--|   The least common multiple of ${n+1, \dotsc, n+k}$.
-- An empty interval (`k ≤ 0`) gives the empty lcm `1`.
-- total

/-! ## Tags of operations not declared in this module -/
