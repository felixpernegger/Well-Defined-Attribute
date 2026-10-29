module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import all Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Clique`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Clique` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Clique`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev SimpleGraph.IsClique.{u_1} {α : Type u_1} (G : SimpleGraph α) (s : Set α) : Prop
--|   A clique in a graph is a set of vertices that are pairwise adjacent.
-- total

--| def SimpleGraph.CliqueFree.{u_1} {α : Type u_1} (G : SimpleGraph α) (n : ℕ) : Prop
--|   `G.CliqueFree n` means that `G` has no `n`-cliques.
-- total

--| def SimpleGraph.topEmbeddingOfNotCliqueFree.{u_1} {α : Type u_1} {G : SimpleGraph α}
--|    {n : ℕ} (h : ¬G.CliqueFree n) : SimpleGraph.completeGraph (Fin n) ↪g G
--|   An embedding of a complete graph that witnesses the fact that the graph is not clique-free.
-- total

--| def SimpleGraph.completeMultipartiteGraph.topEmbedding.{u_3, u_4} {ι : Type u_3}
--|    (V : ι → Type u_4) (f : (i : ι) → V i) :
--|    ⊤ ↪g SimpleGraph.completeMultipartiteGraph V
--|   Embedding of the complete graph on `ι` into `completeMultipartiteGraph` on `ι` nonempty parts
-- total

--| def SimpleGraph.CliqueFreeOn.{u_1} {α : Type u_1} (G : SimpleGraph α) (s : Set α)
--|    (n : ℕ) : Prop
--|   `G.CliqueFreeOn s n` means that `G` has no `n`-cliques contained in `s`.
-- total

--| def SimpleGraph.cliqueSet.{u_1} {α : Type u_1} (G : SimpleGraph α) (n : ℕ) :
--|    Set (Finset α)
--|   The `n`-cliques in a graph as a set.
-- total

--| def SimpleGraph.cliqueNum.{u_3} {α : Type u_3} (G : SimpleGraph α) : ℕ
--|   The maximum number of vertices in a clique of a graph `G`.
-- `sSup` in `ℕ`: `0` if the graph has cliques of every size.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.cliqueNum if BddAbove {n | ∃ s, G.IsNClique n s} by
  · exact ⟨0, ∅, by simp⟩

--| def SimpleGraph.cliqueFinset.{u_1} {α : Type u_1} (G : SimpleGraph α) [Fintype α]
--|    [DecidableEq α] [DecidableRel G.Adj] (n : ℕ) : Finset (Finset α)
--|   The `n`-cliques in a graph as a finset.
-- total

--| abbrev SimpleGraph.IsIndepSet.{u_1} {α : Type u_1} (G : SimpleGraph α) (s : Set α) : Prop
--|   An independent set in a graph is a set of vertices that are pairwise not adjacent.
-- total

--| def SimpleGraph.IndepSetFree.{u_1} {α : Type u_1} (G : SimpleGraph α) (n : ℕ) : Prop
--|   `G.IndepSetFree n` means that `G` has no `n`-independent sets.
-- total

--| def SimpleGraph.IndepSetFreeOn.{u_1} {α : Type u_1} (G : SimpleGraph α) (s : Set α)
--|    (n : ℕ) : Prop
--|   `G.IndepSetFreeOn s n` means that `G` has no `n`-independent sets contained in `s`.
-- total

--| def SimpleGraph.indepSetSet.{u_1} {α : Type u_1} (G : SimpleGraph α) (n : ℕ) :
--|    Set (Finset α)
--|   The `n`-independent sets in a graph as a set.
-- total

--| def SimpleGraph.indepNum.{u_3} {α : Type u_3} (G : SimpleGraph α) : ℕ
--|   The maximal number of vertices of an independent set in a graph `G`.
-- `sSup` in `ℕ`: `0` if the graph has independent sets of every size.
declare_well_defined {α : Type*} (G : SimpleGraph α) :
  G.indepNum if BddAbove {n | ∃ s, G.IsNIndepSet n s} by
  · exact ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩

--| def SimpleGraph.indepSetFinset.{u_1} {α : Type u_1} (G : SimpleGraph α) [Fintype α]
--|    [DecidableEq α] [DecidableRel G.Adj] (n : ℕ) : Finset (Finset α)
--|   The `n`-independent sets in a graph as a finset.
-- total

/-! ## Tags of operations not declared in this module -/
