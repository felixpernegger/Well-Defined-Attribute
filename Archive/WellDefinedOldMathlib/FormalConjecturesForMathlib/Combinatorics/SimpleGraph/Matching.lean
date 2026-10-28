import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.Order.Archimedean.Real.Basic
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import WellDefinedOldMathlib.Mathlib.Data.ZMod.Basic
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.matchingNumber.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℝ
--|   `matchingNumber G` is the size of a maximum matching of `G`.
-- `sSup` in `ℝ` of a nonempty (empty matching), bounded (finite graph) set.
-- total

/-! ## Tags of operations not declared in this module -/
