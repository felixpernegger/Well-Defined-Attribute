module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.QuasiLineGraph
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.QuasiLineGraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.QuasiLineGraph`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.QuasiLineGraph` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.QuasiLineGraph`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsQuasiLineGraph.{u_2} {V : Type u_2} (G : SimpleGraph V) : Prop
--|   A graph is a quasi-line graph if the neighborhood of every vertex can be partitioned into two
--|   cliques.
-- total

/-! ## Tags of operations not declared in this module -/
