import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.CycleGraph`

Mirror of `Mathlib.Combinatorics.SimpleGraph.CycleGraph` (see `old/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.CycleGraph`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.cycleGraph (n : ℕ) : SimpleGraph (Fin n)
--|   Cycle graph over `Fin n`
-- `cycleGraph 0`, `1` and `2` are not cycles (`⊥` and a single edge).
declare_well_defined (n : ℕ) : SimpleGraph.cycleGraph n if 3 ≤ n

--| def SimpleGraph.cycleGraph.cycle (n : ℕ) : (SimpleGraph.cycleGraph (n + 3)).Walk 0 0
--|   The Eulerian cycle of `cycleGraph (n + 3)`
-- total

/-! ## Tags of operations not declared in this module -/
