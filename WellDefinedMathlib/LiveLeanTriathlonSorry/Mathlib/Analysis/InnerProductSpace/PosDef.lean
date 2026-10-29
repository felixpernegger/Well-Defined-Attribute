module

public import LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef
import all LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Trace

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Analysis.InnerProductSpace.PosDef`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def LinearMap.IsPosDef.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜]
--|    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (T : E →ₗ[𝕜] E) : Prop
-- `T.det ≠ 0` uses `LinearMap.det`, which is `1` without a finite basis: in infinite dimensions
-- `IsPosDef` is just `IsPositive`. The body gives `T.IsPositive → Module.Finite 𝕜 E`.
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →ₗ[𝕜] E) : T.IsPosDef if T.IsPositive → FiniteDimensional 𝕜 E by
  · have := h_wd h
    infer_instance

/-! ## Tags of operations not declared in this module -/
