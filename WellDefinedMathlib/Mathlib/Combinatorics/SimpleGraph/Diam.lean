module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Diam`

The tags that can first be stated in `Mathlib.Combinatorics.SimpleGraph.Diam` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.diam.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   The diameter is the greatest distance between any two vertices, with the value `0` in case the
--|   distances are not bounded above, or the graph is not connected.
-- Questionable: `0` for unbounded distances or disconnected graphs is documented, but it
-- is not a diameter.
declare_well_defined {α : Type*} (G : SimpleGraph α) : G.diam if G.ediam ≠ ⊤

--| def SimpleGraph.radius.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ∞
--|   The radius of a simple graph is the minimum eccentricity of any vertex.
-- The infimum of no eccentricities is `⊤`.
declare_well_defined {α : Type*} (G : SimpleGraph α) : G.radius if Nonempty α

/-! ## Tags of operations not declared in this module -/
