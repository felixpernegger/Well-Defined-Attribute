import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlibNew.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.Gauge
import WellDefinedMathlibNew.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlibNew.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import WellDefinedMathlibNew.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.Hadamard
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Trace
import WellDefinedMathlibNew.Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue` (see
`new/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def LinearMap.singularValuesFin'.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2}
--|    {F : Type u_3} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
--|    (hn : Module.finrank 𝕜 E = n) [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (l : E →ₗ[𝕜] F) : Fin n → ℝ
-- `√` of the eigenvalues of `l† ∘ l`, which are nonnegative (`isPositive_adjoint_comp_self`).
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined trusted {𝕜 E F : Type*} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (hn : Module.finrank 𝕜 E = n) [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (l : E →ₗ[𝕜] F)
    (i : Fin n) :
  LinearMap.singularValuesFin' hn l i if []

/-! ## Tags of operations not declared in this module -/
