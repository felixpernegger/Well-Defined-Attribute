module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism`

The tags that can first be stated in
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SubgraphIsomorphism` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
