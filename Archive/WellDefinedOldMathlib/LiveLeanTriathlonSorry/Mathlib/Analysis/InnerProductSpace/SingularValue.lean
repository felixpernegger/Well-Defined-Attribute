import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedOldMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedOldMathlib.Mathlib.Analysis.Convex.Gauge
import WellDefinedOldMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedOldMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedOldMathlib.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import WellDefinedOldMathlib.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Trace
import WellDefinedOldMathlib.Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def LinearMap.singularValuesFin'.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2}
--|    {F : Type u_3} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
--|    (hn : Module.finrank 𝕜 E = n) [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (l : E →ₗ[𝕜] F) : Fin n → ℝ
-- `√` of the eigenvalues of `l† ∘ l`, which are nonnegative (`isPositive_adjoint_comp_self`).
declare_well_defined {𝕜 E F : Type*} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (hn : Module.finrank 𝕜 E = n) [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (l : E →ₗ[𝕜] F)
    (i : Fin n) :
  LinearMap.singularValuesFin' hn l i for body
well_defined_iff {𝕜 E F : Type*} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (hn : Module.finrank 𝕜 E = n) [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (l : E →ₗ[𝕜] F)
    (i : Fin n) :
  LinearMap.singularValuesFin' hn l i if [] := by
  intro _ _ _ _ _ _ _ hn _ _ _ _ l i
  wd_unfold
  simpa using ⟨Module.rank_lt_aleph0 _ _,
    (LinearMap.isPositive_adjoint_comp_self l).nonneg_eigenvalues hn i⟩

/-! ## Tags of operations not declared in this module -/
