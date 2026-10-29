module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import all Mathlib.Combinatorics.SimpleGraph.Finite
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Maps
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Finite`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Finite` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Finite`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.edgeFinset.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype ↑G.edgeSet] :
--|    Finset (Sym2 V)
--|   The `edgeSet` of the graph as a `Finset`.
-- total

--| def SimpleGraph.neighborFinset.{u_1} {V : Type u_1} (G : SimpleGraph V) (v : V)
--|    [Fintype ↑(G.neighborSet v)] : Finset V
--|   `G.neighborFinset v` is the `Finset` version of `G.neighborSet v` in case `G` is locally
--|   finite at `v`.
-- total

--| def SimpleGraph.degree.{u_1} {V : Type u_1} (G : SimpleGraph V) (v : V)
--|    [Fintype ↑(G.neighborSet v)] : ℕ
--|   `G.degree v` is the number of vertices adjacent to `v`.
-- total

--| instance SimpleGraph.incidenceSetFintype.{u_1} {V : Type u_1} (G : SimpleGraph V) (v : V)
--|    [Fintype ↑(G.neighborSet v)] : Fintype ↑(G.incidenceSet v)

--| def SimpleGraph.incidenceFinset.{u_1} {V : Type u_1} (G : SimpleGraph V) (v : V)
--|    [Fintype ↑(G.incidenceSet v)] : Finset (Sym2 V)
--|   This is the `Finset` version of `incidenceSet`.
-- total

--| abbrev SimpleGraph.LocallyFinite.{u_1} {V : Type u_1} (G : SimpleGraph V) : Type u_1
--|   A graph is locally finite if every vertex has a finite neighbor set.
-- total

--| def SimpleGraph.IsRegularOfDegree.{u_1} {V : Type u_1} (G : SimpleGraph V)
--|    [G.LocallyFinite] (d : ℕ) : Prop
--|   A locally finite simple graph is regular of degree `d` if every vertex has degree `d`.
-- total

--| abbrev SimpleGraph.neighborSetFintype.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype V]
--|    [DecidableRel G.Adj] (v : V) : Fintype ↑(G.neighborSet v)
--|   `Fintype` for `neighborSet`
-- total

--| def SimpleGraph.minDegree.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype V]
--|    [DecidableRel G.Adj] : ℕ
--|   The minimum degree of all vertices (and `0` if there are no vertices). The key properties of
--|   this are given in `exists_minimal_degree_vertex`, `minDegree_le_degree` and
--|   `le_minDegree_of_forall_le_degree`.
-- Questionable: `0` without vertices is documented, but there is no minimum of no degrees.
declare_well_defined {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
  G.minDegree if Nonempty V

--| def SimpleGraph.maxDegree.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype V]
--|    [DecidableRel G.Adj] : ℕ
--|   The maximum degree of all vertices (and `0` if there are no vertices). The key properties of
--|   this are given in `exists_maximal_degree_vertex`, `degree_le_maxDegree` and
--|   `maxDegree_le_of_forall_degree_le`.
-- `0` without vertices is the supremum of no degrees in `ℕ`.
-- total

/-! ## Tags of operations not declared in this module -/
