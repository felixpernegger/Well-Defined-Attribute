import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedOldMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Trace

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def LinearMap.IsPosDef.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜]
--|    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (T : E →ₗ[𝕜] E) : Prop
-- `T.det ≠ 0` uses `LinearMap.det`, which is `1` without a finite basis: in infinite dimensions
-- `IsPosDef` is just `IsPositive`. The body gives `T.IsPositive → Module.Finite 𝕜 E`.
declare_well_defined {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →ₗ[𝕜] E) : T.IsPosDef for body
well_defined_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →ₗ[𝕜] E) : T.IsPosDef if T.IsPositive → FiniteDimensional 𝕜 E := by
  intros
  wd_unfold
  simp only [Module.Free.of_divisionRing, implies_true, true_and]

/-! ## Tags of operations not declared in this module -/
