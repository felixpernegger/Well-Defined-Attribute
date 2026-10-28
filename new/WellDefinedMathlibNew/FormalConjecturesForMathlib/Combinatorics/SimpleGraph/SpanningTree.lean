import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Archimedean.Real.Basic
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.CycleGraph
import WellDefinedMathlibNew.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree` (see
`new/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.Ls.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℝ
--|   `Ls G` is the maximum number of leaves over all spanning trees of `G`. It is defined to be `0`
--|   when `G` is not connected.
-- Questionable: `0` for disconnected graphs is documented, but they have no
-- spanning tree whose leaves could be counted (`sSup ∅ = 0` in `ℝ`).
declare_well_defined trusted {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
  SimpleGraph.Ls G if G.Connected

/-! ## Tags of operations not declared in this module -/
