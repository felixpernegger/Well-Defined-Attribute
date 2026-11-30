module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import all Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.AlgebraicGeometry.Scheme
public import WellDefinedMathlib.Mathlib.Basic.NNReal.Defs
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Height
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Basic
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic`

Mirror of `Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def AlgebraicGeometry.Scheme.ordHom.{u} {X : AlgebraicGeometry.Scheme}
--|    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsLocallyNoetherian X] (z : ↥X)
--|    (hz : Order.coheight z = 1) : ↑X.functionField →*₀ WithZero (Multiplicative ℤ)
--|   Order of vanishing on a locally Noetherian integral scheme as a monoid with zero hom to `ℤᵐ⁰`.
-- The proof argument guards `coheight z = 1`; `0 ↦ 0` in `ℤᵐ⁰` is honest.
-- total

--| def AlgebraicGeometry.Scheme.ord.{u} {X : AlgebraicGeometry.Scheme}
--|    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsLocallyNoetherian X]
--|    (f : ↑X.functionField) (z : ↥X) : ℤ
--|   The order of vanishing of an element of the function field of a locally Noetherian integral
--|   scheme at a point. This has a junk value of `0` if `f = 0` or if `coheight z ≠ 1`.
declare_well_defined {X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsLocallyNoetherian X] (f : X.functionField) (z : X) :
    AlgebraicGeometry.Scheme.ord f z if [f ≠ 0, Order.coheight z = 1]

/-! ## Tags of operations not declared in this module -/
