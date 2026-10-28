import Mathlib.Analysis.Convex.Gauge
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.Hull
import WellDefinedMathlibNew.Mathlib.Analysis.Real.Sqrt
import WellDefinedMathlibNew.Mathlib.Data.Finset.Sort
import WellDefinedMathlibNew.Mathlib.GroupTheory.OrderOfElement
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlibNew.Mathlib.Topology.MetricSpace.HausdorffDistance
import WellDefinedMathlibNew.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Convex.Gauge`

Mirror of `Mathlib.Analysis.Convex.Gauge` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Convex.Gauge`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def gauge.{u_2} {E : Type u_2} [AddCommGroup E] [Module ℝ E] (s : Set E) (x : E) : ℝ
--|   The Minkowski functional. Given a set `s` in a real vector space, `gauge s` is the functional
--|   which sends `x : E` to the smallest `r : ℝ` such that `x` is in `s` scaled by `r`.
-- `sInf` in `ℝ` of the empty set (`Real.sInf_empty`) is the junk `0` if `x` lies in no
-- `r • s` with `r > 0` (honest value `∞`), e.g. `gauge_of_subset_zero`. Undocumented.
declare_well_defined trusted {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) (x : E) :
  gauge s x if ∃ r : ℝ, 0 < r ∧ r⁻¹ • x ∈ s

--| def gaugeSeminorm.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [AddCommGroup E] [Module ℝ E]
--|    {s : Set E} [RCLike 𝕜] [Module 𝕜 E] [IsScalarTower ℝ 𝕜 E] (hs₀ : Balanced 𝕜 s)
--|    (hs₁ : Convex ℝ s) (hs₂ : Absorbent ℝ s) : Seminorm 𝕜 E
--|   `gauge s` as a seminorm when `s` is balanced, convex and absorbent.
-- The balanced, convex, absorbent hypotheses guard the domain.
-- total

/-! ## Tags of operations not declared in this module -/
