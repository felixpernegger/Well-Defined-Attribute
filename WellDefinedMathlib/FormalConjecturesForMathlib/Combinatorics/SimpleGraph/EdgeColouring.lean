module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsEdgeColouring.{u_1, u_2} {V : Type u_1} {ι : Type u_2}
--|    (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop
--|   `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges of `H`:
--|   the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint.
-- total

--| def SimpleGraph.TopEdgeLabeling.CliqueFree.{u_1, u_2} {V : Type u_1} {ι : Type u_2}
--|    (C : SimpleGraph.TopEdgeLabeling V ι) (n : ℕ) : Prop
--|   A labelling of the edges of the complete graph on `V` by `ι` is `n`-clique-free when no colour
--|   class contains an `n`-clique, that is, when it admits no monochromatic `n`-clique.
-- total

/-! ## Tags of operations not declared in this module -/
