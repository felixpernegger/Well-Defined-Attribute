module

public import FormalConjecturesForMathlib.Geometry.Metric
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Geometry.Metric`

The tags that can first be stated in `FormalConjecturesForMathlib.Geometry.Metric` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def minimalDistinctDistances.{u_1} (X : Type u_1) [MetricSpace X] (n : ℕ) : ℕ
--|   The minimum number of distinct distances determined by a set of `n` points in `X`.
-- `sInf ∅ = 0` in `ℕ` if `X` has fewer than `n` points (exact condition).
declare_well_defined (X : Type*) [MetricSpace X] (n : ℕ) :
  minimalDistinctDistances X n if ∃ points : Finset X, points.card = n by
  · obtain ⟨points, hp⟩ := h_wd
    exact ⟨_, points, hp, rfl⟩

/-! ## Tags of operations not declared in this module -/
