module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.UnitDistancePlaneGraph (V : Set (EuclideanSpace ℝ (Fin 2))) :
--|    SimpleGraph ↑V
--|   A unit distance graph in ℝ²: A graph where the vertices V are a collection of points in ℝ² and
--|   there is an edge between two points if and only if the distance between them is 1.
-- total

--| def SimpleGraph.IntegerDistancePlaneGraph (V : Set (EuclideanSpace ℝ (Fin 2))) :
--|    SimpleGraph ↑V
--|   An integer distance graph in ℝ²: the same construction with `1` replaced by an arbitrary
--|   positive integer, so two distinct points are adjacent exactly when the distance between them
--|   is a positive whole number.
-- total

--| def SimpleGraph.UnitDistanceEmbeddable.{u_2} {V : Type u_2} (G : SimpleGraph V) (n : ℕ) :
--|    Prop
--|   `G` can be embedded in `ℝ^n` with every edge a unit line segment if there is an injective map
--|   from the vertices of `G` to `ℝ^n` sending any two adjacent vertices to points at distance `1`.
-- total

--| def SimpleGraph.HasDimension.{u_2} {V : Type u_2} (G : SimpleGraph V) (n : ℕ) : Prop
--|   `G` has dimension `n`: the least `m` for which `G` embeds in `ℝ^m` with every edge a unit line
--|   segment.
-- total

/-! ## Tags of operations not declared in this module -/
