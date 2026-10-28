import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Clique
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence` (see
`new/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined trusted {α : Type*} (G : SimpleGraph α) (v : α) :
  G.indepNeighborsCard v if (G.neighborSet v).Finite

--| def SimpleGraph.indepNeighbors.{u_1} {α : Type u_1} (G : SimpleGraph α) (v : α) : ℝ
--|   The same quantity as a real number.
-- The cast of `indepNeighborsCard`.
declare_well_defined {α : Type*} (G : SimpleGraph α) (v : α) :
  G.indepNeighbors v if (G.neighborSet v).Finite

--| def SimpleGraph.averageIndepNeighbors.{u_1} {α : Type u_1} [Fintype α]
--|    (G : SimpleGraph α) : ℝ
--|   Average of `indepNeighbors` over all vertices.
-- Division by `Fintype.card α`: junk `0 / 0` without vertices.
declare_well_defined trusted {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.averageIndepNeighbors if Nonempty α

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
declare_well_defined trusted {α : Type*} [Fintype α] (G : SimpleGraph α) :
  G.minLocalIndependence if Nonempty α

/-! ## Tags of operations not declared in this module -/
