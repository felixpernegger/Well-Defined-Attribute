import Mathlib.AlgebraicGeometry.OrderOfVanishing
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.AlgebraicGeometry.Scheme
import WellDefinedMathlibNew.Mathlib.Basic.NNReal.Defs
import WellDefinedMathlibNew.Mathlib.FieldTheory.Galois.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Height
import WellDefinedMathlibNew.Mathlib.RingTheory.PowerSeries.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.Trace.Defs
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlibNew.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.OrderOfVanishing`

Mirror of `Mathlib.AlgebraicGeometry.OrderOfVanishing` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.OrderOfVanishing`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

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
