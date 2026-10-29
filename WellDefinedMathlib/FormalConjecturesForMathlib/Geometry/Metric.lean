module

public import FormalConjecturesForMathlib.Geometry.Metric
import all FormalConjecturesForMathlib.Geometry.Metric
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Geometry.Metric`

Mirror of `FormalConjecturesForMathlib.Geometry.Metric` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Geometry.Metric`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def unitDistNum.{u_1} {X : Type u_1} [MetricSpace X] (s : Finset X) : ℕ
--|   The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-- total

--| def distanceSet.{u_1} {X : Type u_1} [MetricSpace X] (points : Finset X) : Finset ℝ
--|   The set of distances determined by a finite set of points in a metric space.
-- total

--| def distinctDistances.{u_1} {X : Type u_1} [MetricSpace X] (points : Finset X) : ℕ
--|   Given a finite set of points in a metric space, we define the number of distinct distances
--|   between pairs of points.
-- total

--| def minimalDistinctDistances.{u_1} (X : Type u_1) [MetricSpace X] (n : ℕ) : ℕ
--|   The minimum number of distinct distances determined by a set of `n` points in `X`.
-- `sInf ∅ = 0` in `ℕ` if `X` has fewer than `n` points (exact condition).
declare_well_defined (X : Type*) [MetricSpace X] (n : ℕ) :
  minimalDistinctDistances X n if ∃ points : Finset X, points.card = n by
  · obtain ⟨points, hp⟩ := h_wd
    exact ⟨_, points, hp, rfl⟩
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

--| def distanceMultiplicity.{u_1} {X : Type u_1} [MetricSpace X] (points : Finset X)
--|    (d : ℝ) : ℕ
--|   The multiplicity of the distance `d` determined by `points`, that is, the number of unordered
--|   pairs of distinct points at distance `d` apart.
-- Ordered pairs come in pairs, so `/ 2` is exact.
-- total

--| def distinctDistancesFrom.{u_1} {X : Type u_1} [MetricSpace X] (points : Finset X)
--|    (pt : X) : ℕ
--|   Given a finite set of points in a metric space, we define the number of distinct distances
--|   between a given point and all other points.
-- total

/-! ## Tags of operations not declared in this module -/
