module

public import Mathlib.Analysis.Normed.Algebra.Exponential
import all Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MonoidAlgebra.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.Basic.Complex.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Analysis.Normed.Algebra.Exponential`

Mirror of `Mathlib.Analysis.Normed.Algebra.Exponential` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.Normed.Algebra.Exponential`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def NormedSpace.expSeries.{u_1, u_2} (𝕂 : Type u_1) (𝔸 : Type u_2) [Field 𝕂] [Ring 𝔸]
--|    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] :
--|    FormalMultilinearSeries 𝕂 𝔸 𝔸
--|   `expSeries 𝕂 𝔸` is the `FormalMultilinearSeries` whose `n`-th term is the map `(xᵢ) : 𝔸ⁿ ↦
--|   (1/n! : 𝕂) • ∏ xᵢ`. Its sum is the exponential map `NormedSpace.exp : 𝔸 → 𝔸`.
-- The coefficient `(n !)⁻¹` is the junk `0⁻¹ = 0` once `n !` vanishes in `𝕂`.
declare_well_defined (𝕂 𝔸 : Type*) [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] :
    NormedSpace.expSeries 𝕂 𝔸 if CharZero 𝕂 by
  · exact_mod_cast Nat.factorial_ne_zero n

--| def NormedSpace.exp.{u_3} {𝔸 : Type u_3} [Ring 𝔸] [TopologicalSpace 𝔸]
--|    [IsTopologicalRing 𝔸] (x : 𝔸) : 𝔸
--|   `NormedSpace.exp : 𝔸 → 𝔸` is the exponential map. It is defined as the sum of the
--|   `FormalMultilinearSeries` `expSeries ℚ 𝔸`.
--|
--|   If `𝔸` can't be equipped with a `ℚ`-algebra structure, we use the junk value `1`. For details
--|   on why this approach is taken, see the module documentation for
--|   `Mathlib/Analysis/Normed/Algebra/Exponential.lean`.
--|
--|   …
-- Only the documented junk; the `tsum` of the series is also junk (`0`) when it does not
-- converge, which never happens in Banach algebras, so summability is not required here.
declare_well_defined {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (x : 𝔸) :
    NormedSpace.exp x if Nonempty (Algebra ℚ 𝔸) by
  infer_instance

--| def NormedSpace.invertibleExpOfMemBall.{u_1, u_2} {𝕂 : Type u_1} {𝔸 : Type u_2}
--|    [NontriviallyNormedField 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
--|    [CharZero 𝕂] {x : 𝔸} (hx : x ∈ Metric.eball 0 (NormedSpace.expSeries 𝕂 𝔸).radius) :
--|    Invertible (NormedSpace.exp x)
--|   `NormedSpace.exp x` has explicit two-sided inverse `NormedSpace.exp (-x)`.
-- total

--| def NormedSpace.invertibleExp.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
--|    [CompleteSpace 𝔸] (x : 𝔸) : Invertible (NormedSpace.exp x)
--|   `NormedSpace.exp x` has explicit two-sided inverse `NormedSpace.exp (-x)`.
-- total

/-! ## Tags of operations not declared in this module -/
