module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.aprime.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ
--|   The maximum cardinality among all independent sets `s` that maximize the quantity `|s| -
--|   |N(s)|`, where `N(s)` is the neighborhood of the set `s`.
-- `∅` is an independent set, so both maxima exist and `getD 0` is never used.
-- total

--| def SimpleGraph.indepNeighborsCard.{u_1} {α : Type u_1} (G : SimpleGraph α) (v : α) : ℕ
--|   Independence number of the neighbourhood of `v`.
-- `Fintype α` is not an argument: `indepNum` of the neighbourhood is the `sSup` junk `0`
-- if it has independent sets of every size. Finiteness of the neighbourhood is sufficient
-- (the exact condition is boundedness, as for `indepNum`).
declare_well_defined {α : Type*} (G : SimpleGraph α) (v : α) :
  G.indepNeighborsCard v if (G.neighborSet v).Finite by
  · have : Fintype (G.neighborSet v) := h_wd.fintype
    refine ⟨Fintype.card (G.neighborSet v), ?_⟩
    rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    exact Finset.card_le_univ s

--| def SimpleGraph.indepNeighbors.{u_1} {α : Type u_1} (G : SimpleGraph α) (v : α) : ℝ
--|   The same quantity as a real number.
-- The cast of `indepNeighborsCard`.
declare_well_defined {α : Type*} (G : SimpleGraph α) (v : α) :
  G.indepNeighbors v if (G.neighborSet v).Finite

--| def SimpleGraph.averageIndepNeighbors.{u_1} {α : Type u_1} [Fintype α]
--|    (G : SimpleGraph α) : ℝ
--|   Average of `indepNeighbors` over all vertices.
-- Division by `Fintype.card α`: junk `0 / 0` without vertices.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.averageIndepNeighbors if Nonempty α by
  · intro x _
    exact Set.toFinite _
  · have := h_wd
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

--| abbrev SimpleGraph.l.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℝ
--|   Abbreviation for the average independence number of the neighborhoods.
-- `l` is an `abbrev` for `averageIndepNeighbors`; the pattern keeps it as the head.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) : G.l if Nonempty α

--| abbrev SimpleGraph.l_avg.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℝ
--|   The same quantity under a different name, used in some conjectures.
-- `l_avg` is an `abbrev` for `averageIndepNeighbors`; the pattern keeps it as the head.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) : G.l_avg if Nonempty α

--| def SimpleGraph.computable_indep_num.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Computable independence number via powerset enumeration.
-- total

--| def SimpleGraph.maxLocalIndependence.{u_1} {α : Type u_1} [Fintype α]
--|    (G : SimpleGraph α) : ℕ
--|   Maximum local independence number over all vertices. For each vertex, we compute the
--|   independence number of the subgraph induced by its neighbors, and take the maximum over all
--|   vertices.
-- `0` without vertices is the supremum `⊥` of no values (as `SimpleGraph.maxDegree`).
-- total

--| def SimpleGraph.minLocalIndependence.{u_1} {α : Type u_1} [Fintype α]
--|    (G : SimpleGraph α) : ℕ
--|   Minimum local independence number over all vertices. For each vertex, we compute the
--|   independence number of the subgraph induced by its neighbors, and take the minimum over all
--|   vertices.
-- `Finset.min` of no values, `getD 0`: junk `0` without vertices (as `minDegree`).
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.minLocalIndependence if Nonempty α by
  · intro x _
    have : Fintype (G.neighborSet x) := Fintype.ofFinite _
    refine ⟨Fintype.card (G.neighborSet x), ?_⟩
    rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    exact Finset.card_le_univ s

/-! ## Tags of operations not declared in this module -/
