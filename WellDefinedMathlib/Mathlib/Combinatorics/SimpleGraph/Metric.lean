module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Metric`

The tags that can first be stated in `Mathlib.Combinatorics.SimpleGraph.Metric` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.dist.{u_1} {V : Type u_1} (G : SimpleGraph V) (u v : V) : ℕ
--|   The distance between two vertices is the length of the shortest walk between them. If no such
--|   walk exists, this uses the junk value of `0`.
declare_well_defined {V : Type*} (G : SimpleGraph V) (u v : V) : G.dist u v
    if G.Reachable u v by
  · exact SimpleGraph.edist_ne_top_iff_reachable.2 h_wd

/-! ## Tags of operations not declared in this module -/
