import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlib.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
import WellDefinedMathlib.Mathlib.LinearAlgebra.Trace
import WellDefinedMathlib.Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.SingularValue` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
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
-- trusted: false obligation, the binder `hn : finrank 𝕜 E = n` needs `Module.rank 𝕜 E < ℵ₀`,
-- but comes before `[FiniteDimensional 𝕜 E]` in the signature
declare_well_defined trusted {𝕜 E F : Type*} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (hn : Module.finrank 𝕜 E = n) [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (l : E →ₗ[𝕜] F)
    (i : Fin n) :
  LinearMap.singularValuesFin' hn l i if []

/-! ## Tags of operations not declared in this module -/
