module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Finite`

The tags that can first be stated in `Mathlib.Combinatorics.SimpleGraph.Finite` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.minDegree.{u_1} {V : Type u_1} (G : SimpleGraph V) [Fintype V]
--|    [DecidableRel G.Adj] : ℕ
--|   The minimum degree of all vertices (and `0` if there are no vertices). The key properties of
--|   this are given in `exists_minimal_degree_vertex`, `minDegree_le_degree` and
--|   `le_minDegree_of_forall_le_degree`.
-- Questionable: `0` without vertices is documented, but there is no minimum of no degrees.
declare_well_defined {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
  G.minDegree if Nonempty V

/-! ## Tags of operations not declared in this module -/
