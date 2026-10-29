module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Maps
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsUniqueSubgraph.{u_1} {V : Type u_1} (G H : SimpleGraph V) : Prop
--|   `G` is a **unique subgraph** of `H` if there is exactly one subgraph of `H` isomorphic to `G`.
--|   Subgraphs of `H` are taken in the spanning sense: elements `G' ≤ H` of the lattice
--|   `SimpleGraph V`, i.e. subsets of the edges of `H` (not necessarily induced).
-- total

--| def SimpleGraph.uniqueSubgraphCount.{u_1} {V : Type u_1} (H : SimpleGraph V) : ℕ
--|   The number of distinct unique subgraphs of `H`: the number of isomorphism classes of graphs
--|   that occur exactly once as a subgraph of `H`. Each such class contains exactly one subgraph `G
--|   ≤ H` (uniqueness forbids a second isomorphic copy), so counting those representatives counts
--|   the classes.
-- `Set.ncard`: junk `0` if `H` has infinitely many unique subgraphs (possible only for
-- infinite `V`).
declare_well_defined {V : Type*} (H : SimpleGraph V) :
  H.uniqueSubgraphCount if {G : SimpleGraph V | G ≤ H ∧ G.IsUniqueSubgraph H}.Finite

/-! ## Tags of operations not declared in this module -/
