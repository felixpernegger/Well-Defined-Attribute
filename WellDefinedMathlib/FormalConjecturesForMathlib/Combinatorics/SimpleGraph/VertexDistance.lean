module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Metric
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.distToSet.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) (v : α)
--|    (S : Set α) : ℕ
--|   Distance from a vertex to a finite set.
-- `0` for empty `S` (undocumented; the distance to `∅` is `⊤`), and the `G.dist` junk `0` for
-- unreachable members of `S` lowers the minimum. Sufficient, not exact (`v ∈ S` is also fine).
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) (v : α) (S : Set α) :
  G.distToSet v S if [S.Nonempty, ∀ s ∈ S, G.Reachable v s]

--| def SimpleGraph.averageDistance.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℝ
--|   Average distance of `G`.
-- `0` with fewer than two vertices (undocumented; no pairs to average), and the `G.dist` junk
-- `0` for unreachable pairs (the honest average is `⊤`).
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.averageDistance if [1 < Fintype.card α, G.Connected] by
  · intro x _ y _
    exact h_wd_2.preconnected x y
  · have h : (1 : ℝ) < Fintype.card α := by exact_mod_cast h_wd_1
    exact (mul_pos (by linarith) (by linarith)).ne'

--| def SimpleGraph.isInducedPath.{u_1} {α : Type u_1} (G : SimpleGraph α) (l : List α) : Prop
--|   Check if a list of vertices forms an induced path in `G`.
-- total

--| def SimpleGraph.path.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) : ℕ
--|   The path number of a graph: The number of vertices of a largest induced path of the graph.
-- `[]` is an induced path, so `max` is never empty and `getD 0` is unused.
-- total

--| def SimpleGraph.ecc.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) (S : Set α) : ℕ
--|   Auxiliary quantity `ecc` used in conjecture 34.
-- Maximum of `distToSet` over `v ∉ S` (`0` for `S = univ` is the `⊥` of no values); inherits
-- the junk of `distToSet`. `G.Connected` is sufficient, not exact.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) (S : Set α) :
  G.ecc S if [S.Nonempty, G.Connected] by
  · intro x _
    exact ⟨h_wd_1, fun s _ => h_wd_2.preconnected x s⟩

--| def SimpleGraph.distMin.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) (S : Set α) : ℕ
--|   The minimum distance between distinct vertices of $S$: $\min \{\operatorname{dist}_G(u, v)
--|   \mid u, v \in S, u \ne v\}$. Returns `0` when $S$ contains fewer than two vertices.
-- Questionable: `0` for fewer than two vertices is documented, but there is no minimum
-- of no distances. Undocumented: the `G.dist` junk `0` for unreachable pairs (exact condition).
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (S : Set α) :
  G.distMin S if [S.Nontrivial, ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v]

--| def SimpleGraph.eccSet.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) (S : Set α) :
--|    ℕ
--|   The **eccentricity of a set** `S`: the maximum, over all vertices `v` of `G`, of the minimum
--|   distance from `v` to any vertex in `S`. (This includes vertices in `S` itself, which
--|   contribute distance `0`.) Returns `0` when `S` is empty.
--|
--|   Unlike `ecc`, which restricts the outer maximum to vertices `v ∉ S`, `eccSet` does not exclude
--|   any vertex; it is the conventional definition of "set eccentricity" used in DeLaVina's WOWII
--|   conjectures 142, 145 and 146.
-- Questionable: `0` for empty `S` is documented, but every vertex is at distance `⊤`
-- from `∅`. Undocumented: the junk of `distToSet` for unreachable vertices; `G.Connected` is
-- sufficient, not exact.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) (S : Set α) :
  G.eccSet S if [S.Nonempty, G.Connected] by
  · intro x _
    exact ⟨h_wd_1, fun s _ => h_wd_2.preconnected x s⟩
  · intro x _
    exact ⟨h_wd_1, fun s _ => h_wd_2.preconnected x s⟩

--| def SimpleGraph.distMaxSet.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    (S : Set α) : ℕ
--|   The maximum distance between two vertices of a set `S`: $\operatorname{dist}_{\max}(S) =
--|   \max\{\operatorname{dist}_G(u,v) \mid u, v \in S\}$. Returns `0` when `S` is empty or a
--|   singleton.
--|
--|   This is DeLaVina's `dist_max(S)` invariant ("distance between maximum degree vertices" when `S
--|   = M`), used in WOWII conjecture 18. It is distinct from `eccSet`, which measures distances
--|   from arbitrary vertices *to* the set.
-- The documented `0` for empty or singleton `S` is honest (`⊥` of no values, resp. `dist u u`).
-- The `G.dist` junk `0` for unreachable pairs hides the honest `⊤` (exact condition).
-- trusted: false obligation, needs `G.Reachable p.1 p.2` for all pairs `p`: the guard of the
-- `Finset.sup` over `members ×ˢ members` (pairs in `S`) is not used (the tag is exact)
declare_well_defined trusted {α : Type*} [Fintype α] (G : SimpleGraph α) (S : Set α) :
  G.distMaxSet S if ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v

--| def SimpleGraph.distAvgSet.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) (S : Set α) : ℝ
--|   The average distance between distinct vertices of a set `S`:
--|   $\operatorname{dist}_{\operatorname{avg}}(S)$ is the mean of $\operatorname{dist}_G(u, v)$
--|   over all ordered pairs $(u, v)$ of distinct vertices of $S$. Returns `0` when $S$ contains
--|   fewer than two vertices.
--|
--|   This is DeLaVina's `dist_avg(S)` invariant ("average distance between maximum degree vertices"
--|   when `S = M`), used in WOWII conjecture 23. It is distinct from `distavg`, which averages the
--|   distances from *all* vertices of `G` to the set.
-- Questionable: `0` for fewer than two vertices is documented, but there is no average
-- of no distances. Undocumented: the `G.dist` junk `0` for unreachable pairs.
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (S : Set α) :
  G.distAvgSet S if [S.Nontrivial, ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v] by
  · exact Nat.cast_ne_zero.2 (Finset.card_pos.2 h).ne'

--| def SimpleGraph.distavg.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) (S : Set α) :
--|    ℝ
--|   Average distance from all vertices to a given set.
-- Average of `distToSet` over all vertices (`0` without vertices, excluded by `S.Nonempty`);
-- inherits the junk of `distToSet`. `G.Connected` is sufficient, not exact.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) (S : Set α) :
  G.distavg S if [S.Nonempty, G.Connected] by
  · intro x _
    exact ⟨h_wd_1, fun s _ => h_wd_2.preconnected x s⟩
  · exact Nat.cast_ne_zero.2 (by omega)

--| def SimpleGraph.graphSquare.{u_1} {α : Type u_1} (G : SimpleGraph α) : SimpleGraph α
--|   The **square** of a graph `G`, denoted `G²`: two distinct vertices are adjacent iff their
--|   distance in `G` is at most 2.
--|
--|   The bound uses the extended distance `SimpleGraph.edist`, which is `⊤` for unreachable
--|   vertices. The natural-valued `SimpleGraph.dist` is `0` there, so it would make distinct
--|   vertices in different components adjacent: the square of the edgeless graph on two vertices
--|   would be the complete graph.
-- Uses `edist`, honest for unreachable vertices.
-- total

--| def SimpleGraph.isInducedC4.{u_1} {α : Type u_1} (G : SimpleGraph α) [DecidableRel G.Adj]
--|    (a b c d : α) : Bool
--|   Check whether four distinct vertices form an induced 4-cycle in `G`. We test all three
--|   perfect-matching pairings of the four vertices to find a cyclic ordering and verify that the
--|   induced subgraph has exactly those 4 edges.
-- Questionable: the docstring presupposes four distinct vertices; otherwise the
-- check can succeed on a single edge (`isInducedC4 G a b a b = true` for `G.Adj a b`).
declare_well_defined {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] (a b c d : α) :
  G.isInducedC4 a b c d if [a ≠ b, a ≠ c, a ≠ d, b ≠ c, b ≠ d, c ≠ d]

--| def SimpleGraph.countInducedC4.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Count of induced C₄ subgraphs of `G`. We count ordered 4-tuples `(a,b,c,d)` of distinct
--|   vertices for which `isInducedC4 G a b c d = true`, then divide by `24 = 4!`.
--|
--|   **Why 24 (and not 8)?** `isInducedC4` tests *all three* perfect-matching pairings of the four
--|   vertices, so any of the `4! = 24` orderings of a fixed unordered induced 4-cycle satisfies the
--|   predicate. Dividing by `8` (the size of the dihedral group `D₄`) would overcount each induced
--|   4-cycle by a factor of `3` — once for each of the three cyclic structures `isInducedC4`
--|   accepts.
-- Each induced `C₄` is counted exactly `24` times; distinctness is guarded.
-- total

--| def SimpleGraph.bfs_dist_aux.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] (target : α) : ℕ → ℕ → Finset α → ℕ
-- skip: BFS helper of `SimpleGraph.computable_dist` (implementation detail)

--| def SimpleGraph.computable_dist.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) : ℕ
--|   Computable graph distance via BFS. Returns 0 if u = v or if v is unreachable from u.
-- Questionable: `0` for unreachable `v` is documented, but there is no path (the
-- distance is `⊤`). It equals `G.dist` (`dist_eq_computable`), tagged the same way.
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (u v : α) :
  G.computable_dist u v if G.Reachable u v

--| def SimpleGraph.computableDistMin.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : ℕ
--|   A computable version of `distMin` for a `Finset` of vertices.
-- Equals `distMin` (`distMin_eq_computableDistMin`), tagged the same way.
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (S : Finset α) :
  G.computableDistMin S if [S.Nontrivial, ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v]

--| def SimpleGraph.computable_avg_dist.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ
--|   Computable average distance as a rational.
-- Equals `averageDistance` (`avg_dist_eq_computable`), tagged the same way.
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
  G.computable_avg_dist if [1 < Fintype.card α, G.Connected] by
  · intro x _ y _
    exact h_wd_2.preconnected x y
  · have h : (1 : ℚ) < Fintype.card α := by exact_mod_cast h_wd_1
    exact (mul_pos (by linarith) (by linarith)).ne'

--| def SimpleGraph.distEven.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) (v : α) : ℕ
--|   `distEven G v` counts the vertices at even distance from `v` in `G`. This is DeLaVina's
--|   `dist_even(v)` invariant appearing in several WOWII conjectures. Distance zero is even, so `v`
--|   itself is always counted.
-- Unreachable vertices have `G.dist` junk `0`, which is even, so they are counted. Exact
-- (`v` reaches every vertex iff `G` is preconnected).
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) (v : α) :
  G.distEven v if G.Preconnected by
  · intro x _
    exact h_wd v x

--| def SimpleGraph.evenDistancePairs.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) :
--|    Finset (α × α)
--|   The set of pairs of distinct vertices with even distance > 0.
-- `dist > 0` excludes the unreachable pairs (`dist = 0` junk).
-- total

--| def SimpleGraph.minEvenDistance.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℕ
--|   Minimum even distance between distinct vertices in `G`. Only positive even distances are
--|   considered. Returns 0 if no such distance exists.
-- Questionable: `0` if there is no positive even distance is documented, but there
-- is no minimum of no distances.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.minEvenDistance if G.evenDistancePairs.Nonempty by
  · intro x hx
    rw [SimpleGraph.evenDistancePairs, Finset.mem_filter] at hx
    by_contra hr
    have := SimpleGraph.dist_eq_zero_of_not_reachable hr
    omega

--| def SimpleGraph.maxEvenDistance.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℕ
--|   Maximum even distance between distinct vertices in `G`. Only positive even distances are
--|   considered. Returns 0 if no such distance exists.
-- The documented `0` without positive even distances is the `⊥` of no values in `ℕ`
-- (as `maxDegree`).
-- total

--| def SimpleGraph.averageEvenDistance.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) :
--|    ℚ
--|   Average even distance between distinct vertices in `G`. Only positive even distances are
--|   considered. Returns 0 if no such distance exists.
-- Questionable: `0` if there is no positive even distance is documented, but there
-- is no average of no distances.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.averageEvenDistance if G.evenDistancePairs.Nonempty by
  · intro x hx
    rw [SimpleGraph.evenDistancePairs, Finset.mem_filter] at hx
    by_contra hr
    have := SimpleGraph.dist_eq_zero_of_not_reachable hr
    omega
  · exact Nat.cast_ne_zero.2 (by omega)

/-! ## Tags of operations not declared in this module -/
