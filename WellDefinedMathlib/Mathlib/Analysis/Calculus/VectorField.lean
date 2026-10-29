module

public import Mathlib.Analysis.Calculus.VectorField
import all Mathlib.Analysis.Calculus.VectorField
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.VectorField`

Mirror of `Mathlib.Analysis.Calculus.VectorField` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Calculus.VectorField`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def VectorField.lieBracket.{u_1, u_2} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (V W : E → E) (x : E) : E
--|   The Lie bracket `[V, W] (x)` of two vector fields at a point, defined as `DW(x) (V x) - DV(x)
--|   (W x)`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (V W : E → E) (x : E) :
    VectorField.lieBracket 𝕜 V W x if [DifferentiableAt 𝕜 V x, DifferentiableAt 𝕜 W x]

--| def VectorField.lieBracketWithin.{u_1, u_2} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (V W : E → E) (s : Set E)
--|    (x : E) : E
--|   The Lie bracket `[V, W] (x)` of two vector fields within a set at a point, defined as `DW(x)
--|   (V x) - DV(x) (W x)` where the derivatives are taken inside `s`.
-- No `UniqueDiffWithinAt 𝕜 s x`, as for `derivWithin`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (V W : E → E) (s : Set E) (x : E) :
    VectorField.lieBracketWithin 𝕜 V W s x if
      [DifferentiableWithinAt 𝕜 V s x, DifferentiableWithinAt 𝕜 W s x]

--| def VectorField.pullback.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3}
--|    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (V : F → F) (x : E) : E
--|   The pullback of a vector field under a function, defined as `(f^* V) (x) = Df(x)^{-1} (V (f
--|   x))`. If `Df(x)` is not invertible, we use the junk value `0`.
-- Differentiability is implied: if `f` is not differentiable, `fderiv` is `0`, which is only
-- invertible on trivial spaces (where `f` is differentiable anyway). It is still stated first,
-- since the condition `(fderiv 𝕜 f x).IsInvertible` itself uses `fderiv`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (V : F → F) (x : E) :
    VectorField.pullback 𝕜 f V x if
      [DifferentiableAt 𝕜 f x, (fderiv 𝕜 f x).IsInvertible]

--| def VectorField.pullbackWithin.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3}
--|    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (V : F → F) (s : Set E)
--|    (x : E) : E
--|   The pullback within a set of a vector field under a function, defined as `(f^* V) (x) =
--|   Df(x)^{-1} (V (f x))` where `Df(x)` is the derivative of `f` within `s`. If `Df(x)` is not
--|   invertible, we use the junk value `0`.
-- As for `pullback`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (V : F → F) (s : Set E) (x : E) :
    VectorField.pullbackWithin 𝕜 f V s x if
      [DifferentiableWithinAt 𝕜 f s x, (fderivWithin 𝕜 f s x).IsInvertible]

/-! ## Tags of operations not declared in this module -/
