module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
import all Mathlib.Geometry.Manifold.VectorField.Pullback
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.VectorField
public import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.VectorField.Pullback`

Mirror of `Mathlib.Geometry.Manifold.VectorField.Pullback` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Manifold.VectorField.Pullback`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def VectorField.mpullbackWithin.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {H : Type u_2} [TopologicalSpace H] {E : Type u_3}
--|    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {H' : Type u_5} [TopologicalSpace H']
--|    {E' : Type u_6} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (V : (x : M') → TangentSpace I' x) (s : Set M)
--|    (x : M) : TangentSpace I x
--|   The pullback of a vector field under a map between manifolds, within a set `s`. If the
--|   derivative of the map within `s` is not invertible, then pullback is given the junk value
--|   zero.
-- Differentiability is implied as for `VectorField.pullback` (`mfderivWithin` is `0` otherwise,
-- invertible only for trivial model spaces, where `M` is discrete), but stated first, since the
-- condition on `mfderivWithin` itself uses it.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*}
    [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {H' : Type*} [TopologicalSpace H']
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M')
    (V : Π x : M', TangentSpace I' x) (s : Set M) (x : M) :
    VectorField.mpullbackWithin I I' f V s x if
      [MDifferentiableWithinAt I I' f s x, (mfderivWithin I I' f s x).IsInvertible]

--| def VectorField.mpullback.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {H : Type u_2} [TopologicalSpace H] {E : Type u_3}
--|    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {H' : Type u_5} [TopologicalSpace H']
--|    {E' : Type u_6} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (V : (x : M') → TangentSpace I' x) (x : M) :
--|    TangentSpace I x
--|   The pullback of a vector field under a map between manifolds. If the derivative of the map is
--|   not invertible, then pullback is given the junk value zero.
-- As for `mpullbackWithin`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*}
    [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {H' : Type*} [TopologicalSpace H']
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M')
    (V : Π x : M', TangentSpace I' x) (x : M) :
    VectorField.mpullback I I' f V x if
      [MDifferentiableAt I I' f x, (mfderiv I I' f x).IsInvertible]

/-! ## Tags of operations not declared in this module -/
