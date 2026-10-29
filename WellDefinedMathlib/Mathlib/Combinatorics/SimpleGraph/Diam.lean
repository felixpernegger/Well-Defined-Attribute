module

public import Mathlib.Combinatorics.SimpleGraph.Diam
import all Mathlib.Combinatorics.SimpleGraph.Diam
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Diam`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Diam` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Diam`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.eccent.{u_1} {α : Type u_1} (G : SimpleGraph α) (u : α) : ℕ∞
--|   The eccentricity of a vertex is the greatest distance between it and any other vertex.
-- `⊤` for disconnected graphs: an honest value in `ℕ∞`.
-- total

--| def SimpleGraph.ediam.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ∞
--|   The extended diameter is the greatest distance between any two vertices, with the value `⊤` in
--|   case the distances are not bounded above, or the graph is not connected.
-- `⊤` for unbounded distances, as documented: an honest value in `ℕ∞`.
-- total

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

--| def SimpleGraph.center.{u_1} {α : Type u_1} (G : SimpleGraph α) : Set α
--|   The center of a simple graph is the set of vertices with eccentricity equal to the radius.
-- total

/-! ## Tags of operations not declared in this module -/
