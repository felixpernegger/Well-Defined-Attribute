module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.averageEccentricity if G.Connected by
  · intro x _
    obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite x
    rw [← hv]
    exact SimpleGraph.edist_ne_top_iff_reachable.2 (h_wd.preconnected x v)
  · have := h_wd.nonempty
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

--| def SimpleGraph.computable_ediam.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   The diameter of a finite graph as a computable natural number: the maximum BFS distance
--|   (`computable_dist`) over all ordered pairs of vertices.
-- `computable_dist` (= `G.dist`) is `0` for unreachable pairs, so a disconnected graph gets a
-- finite value instead of the diameter `⊤`; exact for finite graphs.
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
  G.computable_ediam if G.Preconnected by
  · exact h_wd p.1 p.2

--| def SimpleGraph.computable_eccent.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) : ℕ
--|   The eccentricity of a vertex `u` in a finite graph as a computable natural number: the maximum
--|   BFS distance (`computable_dist`) from `u` to any vertex.
-- As `computable_ediam`: unreachable vertices contribute the junk `0` instead of making the
-- eccentricity `⊤`. Exact (`u` reaches every vertex iff `G` is preconnected).
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (u : α) :
  G.computable_eccent u if G.Preconnected by
  · exact h_wd u v

--| def SimpleGraph.computable_radius.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] : ℕ
--|   The radius of a finite graph as a computable natural number: the minimum, over all vertices,
--|   of the computable eccentricity.
-- As `computable_eccent`: for a disconnected graph every eccentricity is `⊤` (radius `⊤`).
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] [Nonempty α] :
  G.computable_radius if G.Preconnected

/-! ## Tags of operations not declared in this module -/
