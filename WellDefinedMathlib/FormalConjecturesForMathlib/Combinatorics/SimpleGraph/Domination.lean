module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsDominating.{u_1} {α : Type u_1} (G : SimpleGraph α) (D : Set α) : Prop
--|   A set `D` is a dominating set for `G` if every vertex of `G` is either in `D` or adjacent to a
--|   vertex of `D`.
-- total

--| def SimpleGraph.dominationNumber.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   The domination number of a graph `G` is the minimum size of a dominating set. It is `0` if
--|   there are no vertices.
-- `sInf` in `ℕ` of the sizes of finite dominating sets: `Fintype α` is not an argument,
-- so the junk `0` for infinite graphs without a finite dominating set. (`0` without vertices
-- is honest: `∅` dominates.) Holds for every finite graph (`Finset.univ`).
declare_well_defined {α : Type*} (G : SimpleGraph α) :
    G.dominationNumber if ∃ D : Finset α, G.IsDominating (D : Set α) by
  · obtain ⟨D, hD⟩ := h_wd
    exact ⟨D.card, D, hD, rfl⟩
  · simp

--| def SimpleGraph.computable_dom_num.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Computable domination number via powerset enumeration.
-- total

--| def SimpleGraph.IsTotalDominating.{u_1} {α : Type u_1} (G : SimpleGraph α) (D : Set α) :
--|    Prop
--|   A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`.
-- total

--| def SimpleGraph.totalDominationNumber.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   The total domination number of `G`.
-- `sInf` in `ℕ`: junk `0` if there is no finite total dominating set (for finite graphs:
-- if some vertex is isolated).
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.totalDominationNumber if ∃ D : Finset α, G.IsTotalDominating (D : Set α) by
  · obtain ⟨D, hD⟩ := h_wd
    exact ⟨D.card, D, hD, rfl⟩
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

--| def SimpleGraph.IsConnectedDominating.{u_1} {α : Type u_1} (G : SimpleGraph α)
--|    (D : Set α) : Prop
--|   A set is a connected dominating set if it is dominating and induces a connected subgraph.
-- total

--| def SimpleGraph.connectedDominationNumber.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   The connected domination number of `G`.
-- `sInf` in `ℕ`: junk `0` if there is no finite connected dominating set (for finite
-- graphs: if `G` is not connected, including the graph without vertices).
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.connectedDominationNumber if ∃ D : Finset α, G.IsConnectedDominating (D : Set α) by
  · obtain ⟨D, hD⟩ := h_wd
    exact ⟨D.card, D, hD, rfl⟩
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

--| def SimpleGraph.IsIndepDominating.{u_1} {α : Type u_1} (G : SimpleGraph α) (D : Set α) :
--|    Prop
-- total

--| def SimpleGraph.indepDominationNumber.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
-- `sInf` in `ℕ`: junk `0` if there is no finite independent dominating set. Holds for
-- every finite graph (a maximal independent set dominates).
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.indepDominationNumber if ∃ D : Finset α, G.IsIndepDominating (D : Set α) by
  · obtain ⟨D, hD⟩ := h_wd
    exact ⟨D.card, D, hD.1, hD.2, rfl⟩
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

--| def SimpleGraph.IsEdgeCover.{u_1} {α : Type u_1} (G : SimpleGraph α) (M : Set (Sym2 α)) :
--|    Prop
--|   A set of edges is an edge cover if every vertex is incident to some edge in it.
-- total

--| def SimpleGraph.edgeCoverNumber.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   The minimum edge cover number of `G`.
-- `sInf` in `ℕ`: junk `0` if there is no finite edge cover (for finite graphs: if some
-- vertex is isolated).
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.edgeCoverNumber if ∃ M : Finset (Sym2 α), G.IsEdgeCover (M : Set (Sym2 α)) by
  · obtain ⟨M, hM⟩ := h_wd
    exact ⟨M.card, M, hM, rfl⟩
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

--| def SimpleGraph.edgesAdjacent.{u_1} {α : Type u_1} (e e' : Sym2 α) : Prop
-- total

--| def SimpleGraph.IsEdgeDominating.{u_1} {α : Type u_1} (G : SimpleGraph α)
--|    (M : Set (Sym2 α)) : Prop
-- total

--| def SimpleGraph.edgeDominationNumber.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
-- `sInf` in `ℕ`: junk `0` if there is no finite edge dominating set. Holds for every
-- finite graph (the edge set dominates).
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.edgeDominationNumber if ∃ M : Finset (Sym2 α), G.IsEdgeDominating (M : Set (Sym2 α)) by
  · obtain ⟨M, hM⟩ := h_wd
    exact ⟨M.card, M, hM, rfl⟩
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

/-! ## Tags of operations not declared in this module -/
