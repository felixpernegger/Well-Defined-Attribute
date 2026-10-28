import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.IsPathCover.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) (P : Finset (Finset α)) : Prop
--|   A family of paths covering all vertices without overlaps.
-- total

--| def SimpleGraph.pathCoverNumber.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) : ℕ
--|   Minimum size of a path cover of `G`.
-- `sInf` of a nonempty set: the singletons always form a path cover.
-- total

/-! ## Tags of operations not declared in this module -/
