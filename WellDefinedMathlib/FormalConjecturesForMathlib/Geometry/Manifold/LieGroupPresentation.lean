module

public import FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation
import all FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
public import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation`

Mirror of `FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def AdmitsLieGroupStructure.{u} (G : Type u) [Group G] [TopologicalSpace G] : Prop
--|   A topological group admits a Lie group structure if it has a `LieGroupPresentation` in some
--|   finite dimension.
-- total

/-! ## Tags of operations not declared in this module -/
