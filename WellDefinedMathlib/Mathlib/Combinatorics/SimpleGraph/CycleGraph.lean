module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.CycleGraph`

The tags that can first be stated in `Mathlib.Combinatorics.SimpleGraph.CycleGraph` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.cycleGraph (n : ℕ) : SimpleGraph (Fin n)
--|   Cycle graph over `Fin n`
-- `cycleGraph 0`, `1` and `2` are not cycles (`⊥` and a single edge).
-- trusted: false obligation, the adjacency `a - b = 1 ∨ b - a = 1` uses `Fin` subtraction, which
-- wraps around by design (the cycle closes), while its tag asks `b ≤ a`
declare_well_defined trusted (n : ℕ) : SimpleGraph.cycleGraph n if 3 ≤ n

/-! ## Tags of operations not declared in this module -/
