module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.CycleGraph`

Mirror of `Mathlib.Combinatorics.SimpleGraph.CycleGraph` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.CycleGraph`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.cycleGraph (n : ℕ) : SimpleGraph (Fin n)
--|   Cycle graph over `Fin n`
-- `cycleGraph 0`, `1` and `2` are not cycles (`⊥` and a single edge).
-- trusted: false obligation, the adjacency `a - b = 1 ∨ b - a = 1` uses `Fin` subtraction, which
-- wraps around by design (the cycle closes), while its tag asks `b ≤ a`
declare_well_defined trusted (n : ℕ) : SimpleGraph.cycleGraph n if 3 ≤ n

--| def SimpleGraph.cycleGraph.cycle (n : ℕ) : (SimpleGraph.cycleGraph (n + 3)).Walk 0 0
--|   The Eulerian cycle of `cycleGraph (n + 3)`
-- total

/-! ## Tags of operations not declared in this module -/
