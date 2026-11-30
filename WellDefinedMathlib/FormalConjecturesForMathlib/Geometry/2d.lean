module

public import FormalConjecturesForMathlib.Geometry.«2d»
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Data.Set.Triplewise
public import WellDefinedMathlib.FormalConjecturesForMathlib.Geometry.Metric
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import WellDefinedMathlib.Mathlib.Geometry.Euclidean.Angle.Oriented.Affine

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Geometry.2d`

Mirror of `FormalConjecturesForMathlib.Geometry.2d` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `FormalConjecturesForMathlib.Geometry.2d`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Module.orientedEuclideanSpaceFinTwo :
--|    Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)

--| def EuclideanGeometry.NonTrilinear.{u_1, u_2} {V : Type u_1} {P : Type u_2}
--|    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
--|    (A : Set P) : Prop
--|   We say a subset `A` of points in the plane is non-trilinear if it contains no three points
--|   that lie on the same line.
-- total

--| def EuclideanGeometry.NonCollinearFor.{u_1, u_2} {V : Type u_1} {P : Type u_2}
--|    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
--|    (n : ℕ) (S : Set P) : Prop
--|   We say a subset `S` of points is non-collinear for $n$ points if it contains no $n$ points
--|   that lie on the same line.
-- total

--| def EuclideanGeometry.ConvexIndep (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop
--|   `ConvexIndep S` means that `S` consists of extremal points of its convex hull, i.e., the point
--|   set encloses a convex shape. Also known as a "convex-independent set".
-- total

--| def EuclideanGeometry.HasConvexNGon (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop
--|   The set `P` contains a convex `n`-gon. See also `IsConvexPolygon`.
-- total

--| def EuclideanGeometry.IsCcwConvexPolygon.{u_1, u_2} {V : Type u_1} {P : Type u_2} {n : ℕ}
--|    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
--|    [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] (p : Fin n → P) : Prop
--|   The statement that a sequence of points form a counter-clockwise convex polygon.
-- total

--| def EuclideanGeometry.IsConvexPolygon.{u_1, u_2} {V : Type u_1} {P : Type u_2}
--|    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
--|    [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {n : ℕ}
--|    (p : Fin n → P) : Prop
--|   The statement that a sequence of points form a convex polygon.
-- total

--| def EuclideanGeometry.triangle_area.{u_1, u_2} {V : Type u_1} {P : Type u_2}
--|    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
--|    [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] (a b c : P) : ℝ
-- The signed (oriented) area `areaForm (a -ᵥ c) (b -ᵥ c) / 2`; no junk value.
-- total

--| def EuclideanGeometry.maximalDistinctDistancesFrom (n : ℕ) : ℕ
--|   Let $x_1,\ldots,x_n\in \mathbb{R}^2$ and let $R(x_i)=\#\{ \lvert x_j-x_i\rvert : j\neq i\}$,
--|   where the points are ordered such that $$R(x_1)\leq \cdots \leq R(x_n).$$ Let $g(n)$ be the
--|   maximum number of distinct values the $R(x_i)$ can take.
-- `sSup` of a nonempty set of `ℕ` bounded by `n` (the image of an `n`-point set).
-- total

--| def EuclideanGeometry.InGeneralPosition (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop
--|   A collection $x_1, \dots, x_n\in\mathbb{R}^2$ is in _general position_ if no three are
--|   collinear and no four lie on a circle.
--|
--|   Stated for `Set ℝ²` so that infinite collections are covered; a `Finset` argument coerces.
-- total

--| def EuclideanGeometry.IsRightAngled.{u_1, u_2} {V : Type u_1} {P : Type u_2}
--|    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
--|    (a b c : P) : Prop
--|   `a b c` are the vertices of a right-angled triangle: the (unoriented) angle at one of the
--|   three vertices equals `π / 2`.
-- total

--| def EuclideanGeometry.IsIsoscelesTrapezoid (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop
--|   `a b c d` are the vertices, in counter-clockwise order, of an isosceles trapezoid: they are in
--|   strictly convex position, the side `ab` is parallel to the side `cd` (the two bases), and the
--|   diagonals `ac` and `bd` have equal length. One pair of parallel sides together with equal
--|   diagonals is the classical characterization of an isosceles trapezoid; in particular it rules
--|   out non-rectangular parallelograms.
-- total

--| def IsIsosceles.{u_1} {α : Type u_1} [Dist α] (p q r : α) : Prop
-- total

--| def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) : Prop
-- total

--| def Set.IsIsoscelesFree.{u_1} {α : Type u_1} [Dist α] (A : Set α) : Prop
--|   A set is isosceles-free if no three distinct points in it form an isosceles triangle.
-- total

/-! ## Tags of operations not declared in this module -/
