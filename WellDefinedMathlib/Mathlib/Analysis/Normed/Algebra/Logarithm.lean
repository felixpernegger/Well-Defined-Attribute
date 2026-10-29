module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
import all Mathlib.Analysis.Normed.Algebra.Logarithm
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Analysis.Normed.Algebra.Logarithm`

Mirror of `Mathlib.Analysis.Normed.Algebra.Logarithm` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.Normed.Algebra.Logarithm`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def NormedSpace.logSeries.{u_1, u_2} (𝕂 : Type u_1) (𝔸 : Type u_2) [Field 𝕂] [Ring 𝔸]
--|    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] :
--|    FormalMultilinearSeries 𝕂 𝔸 𝔸
--|   `logSeries 𝕂 𝔸` is the `FormalMultilinearSeries` whose `n`-th term is the map `(xᵢ) : 𝔸ⁿ ↦
--|   ((-1) ^ (n + 1) / n : 𝕂) • ∏ xᵢ`; its `0`-th term is `0` since `1 / 0 = 0`. The corresponding
--|   sum evaluated at `x - 1` is the logarithm `NormedSpace.log x`.
-- The `0`-th term `0` is honest (documented), but `(-1) ^ (n + 1) / n` is junk once `n`
-- vanishes in `𝕂` for some `n ≠ 0`.
-- trusted: false obligation, the term `(-1) ^ (n + 1) / n` needs `(n : 𝕂) ≠ 0` also for `n = 0`
-- (honest documented `0`)
declare_well_defined trusted (𝕂 𝔸 : Type*) [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] :
    NormedSpace.logSeries 𝕂 𝔸 if CharZero 𝕂

--| def NormedSpace.log.{u_3} {𝔸 : Type u_3} [Ring 𝔸] [TopologicalSpace 𝔸]
--|    [IsTopologicalRing 𝔸] (x : 𝔸) : 𝔸
--|   `NormedSpace.log : 𝔸 → 𝔸` is the logarithm `log x = ∑ₙ ((-1) ^ (n + 1) / n) • (x - 1) ^ n`. It
--|   is defined as the sum of the `FormalMultilinearSeries` `logSeries ℚ 𝔸` at `x - 1`, in the same
--|   way as `NormedSpace.exp`, and takes the junk value `0` where the series does not converge.
--|
--|   If `𝔸` can't be equipped with a `ℚ`-algebra structure, we use the junk value `0`.
-- The `∃` picks the (unique, `Subsingleton (Algebra ℚ 𝔸)`) ℚ-algebra structure that the
-- definition chooses with `Classical.choice`; "converges" is read as `Summable` (the series is
-- summed with `tsum`).
declare_well_defined {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    (x : 𝔸) :
    NormedSpace.log x if
      ∃ _ : Algebra ℚ 𝔸, Summable fun n : ℕ => NormedSpace.logSeries ℚ 𝔸 n (fun _ => x - 1) by
  · exact Filter.Eventually.of_forall fun _ => inferInstance

/-! ## Tags of operations not declared in this module -/
