import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity` (see
`new/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.maxEccentricityVertices.{u_1} {α : Type u_1} (G : SimpleGraph α) : Set α
--|   The set of vertices of maximum eccentricity.
-- Compares `eccent` and `ediam` in `ℕ∞`, honest also for disconnected graphs.
-- total

--| def SimpleGraph.averageEccentricity.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) :
--|    ℝ
--|   The average eccentricity of a graph `G`: the mean of `G.eccent v` over all vertices, converted
--|   to a real number. Returns 0 if the graph has no vertices.
-- Questionable: `0` without vertices is documented, but there is no average of no
-- eccentricities. Undocumented: `(G.eccent v).toNat` is the `ENat.toNat` junk `0` for the
-- infinite eccentricities of a disconnected graph. `G.Connected` (which includes `Nonempty α`)
-- is exact.
declare_well_defined trusted {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.averageEccentricity if G.Connected

--| def SimpleGraph.computable_ediam.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   The diameter of a finite graph as a computable natural number: the maximum BFS distance
--|   (`computable_dist`) over all ordered pairs of vertices.
-- `computable_dist` (= `G.dist`) is `0` for unreachable pairs, so a disconnected graph gets a
-- finite value instead of the diameter `⊤`; exact for finite graphs.
declare_well_defined trusted {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
  G.computable_ediam if G.Preconnected

--| def SimpleGraph.computable_eccent.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) : ℕ
--|   The eccentricity of a vertex `u` in a finite graph as a computable natural number: the maximum
--|   BFS distance (`computable_dist`) from `u` to any vertex.
-- As `computable_ediam`: unreachable vertices contribute the junk `0` instead of making the
-- eccentricity `⊤`. Exact (`u` reaches every vertex iff `G` is preconnected).
declare_well_defined trusted {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (u : α) :
  G.computable_eccent u if G.Preconnected

--| def SimpleGraph.computable_radius.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] : ℕ
--|   The radius of a finite graph as a computable natural number: the minimum, over all vertices,
--|   of the computable eccentricity.
-- As `computable_eccent`: for a disconnected graph every eccentricity is `⊤` (radius `⊤`).
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] [Nonempty α] :
  G.computable_radius if G.Preconnected

/-! ## Tags of operations not declared in this module -/
