module

public import Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Convex.Gauge`

The tags that can first be stated in `Mathlib.Analysis.Convex.Gauge` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def gauge.{u_2} {E : Type u_2} [AddCommGroup E] [Module ℝ E] (s : Set E) (x : E) : ℝ
--|   The Minkowski functional. Given a set `s` in a real vector space, `gauge s` is the functional
--|   which sends `x : E` to the smallest `r : ℝ` such that `x` is in `s` scaled by `r`.
-- `sInf` in `ℝ` of the empty set (`Real.sInf_empty`) is the junk `0` if `x` lies in no
-- `r • s` with `r > 0` (honest value `∞`), e.g. `gauge_of_subset_zero`. Undocumented.
declare_well_defined {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (x : E) :
  gauge s x if ∃ r : ℝ, 0 < r ∧ r⁻¹ • x ∈ s by
  · obtain ⟨r, hr, h⟩ := h_wd
    exact ⟨r, hr, r⁻¹ • x, h, by simp [smul_smul, hr.ne']⟩
  · exact ⟨0, fun r hr => hr.1.le⟩

/-! ## Tags of operations not declared in this module -/
