import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.CircleIntegral
import WellDefinedMathlibNew.Mathlib.NumberTheory.ArithmeticFunction.LFunction
import WellDefinedMathlibNew.Mathlib.NumberTheory.LSeries.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.PowerSeries.Inverse
import WellDefinedMathlibNew.Mathlib.RingTheory.RamificationInertia.Inertia
import WellDefinedMathlibNew.Mathlib.RingTheory.RamificationInertia.Ramification
import WellDefinedMathlibNew.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction`

Mirror of `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.EllipticCurve.LFunction`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def WeierstrassCurve.localPolynomial.{u_1, u_2} (R : Type u_1) [CommRing R] [IsDomain R]
--|    [IsDiscreteValuationRing R] {K : Type u_2} [Field K] [Algebra R K]
--|    [IsFractionRing R K] (W : WeierstrassCurve K) : Polynomial ℤ
--|   The local polynomial associated to a Weierstrass curve `W` over a nonarchimedean local field.
--|   In the case of good reduction it is given by `1 - a T + q T ^ 2` where `q` is the cardinality
--|   of the residue field `κ` and `a = q + 1 - |W(κ)|`. Note that `q` (and also `|W(κ)|`) is
--|   defined via `Nat.card`, so `q` has junk value `0` when the residue field is infinite.
declare_well_defined trusted (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    W.localPolynomial R if Finite (IsLocalRing.ResidueField R)

--| def WeierstrassCurve.localPowerSeries.{u_1, u_2} (R : Type u_1) [CommRing R] [IsDomain R]
--|    [IsDiscreteValuationRing R] {K : Type u_2} [Field K] [Algebra R K]
--|    [IsFractionRing R K] (W : WeierstrassCurve K) : PowerSeries ℤ
--|   The local power series associated to a Weierstrass curve over a nonarchimedean local field.
-- Inherits the junk `q = Nat.card κ = 0` of `localPolynomial` for infinite residue fields.
declare_well_defined trusted (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    W.localPowerSeries R if Finite (IsLocalRing.ResidueField R)

--| def WeierstrassCurve.localEulerFactor.{u_1, u_2} (R : Type u_1) [CommRing R] [IsDomain R]
--|    [IsDiscreteValuationRing R] {K : Type u_2} [Field K] [Algebra R K]
--|    [IsFractionRing R K] (W : WeierstrassCurve K) : ArithmeticFunction ℤ
--|   The local Euler factor associated to a Weierstrass curve over a nonarchimedean local field.
-- `ofPowerSeries q` needs `1 < q`, and `q = Nat.card κ` is junk for infinite residue fields.
declare_well_defined (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) (n : ℕ) :
    W.localEulerFactor R n if Finite (IsLocalRing.ResidueField R)

--| def WeierstrassCurve.LFunction.{u_1} {K : Type u_1} [Field K] [NumberField K]
--|    (W : WeierstrassCurve K) : ArithmeticFunction ℤ
--|   The L-function of a Weierstrass curve `W` over a number field `K` as a formal Dirichlet
--|   series.
--|
--|   For each prime ideal `p` of the ring of integers of `K` with norm `‖p‖` residue field `κ_p`,
--|   we define the local polynomial `fₚ(T)` as:
--|   * `fₚ = 1 - aₚ T + ‖p‖ T ^ 2` where `aₚ = ‖p‖ + 1 - |W(κ_p)|` if `W` has good reduction at
--|   `p`,
--|   …
-- The residue fields of a number field are finite.
-- total

--| def WeierstrassCurve.LSeries.{u_1} {K : Type u_1} [Field K] [NumberField K]
--|    (W : WeierstrassCurve K) (s : ℂ) : ℂ
--|   The L-series of a Weierstrass curve over a number field.
-- `LSeries` is a `tsum`: `0` where the Dirichlet series does not converge (no analytic
-- continuation).
declare_well_defined trusted {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (s : ℂ) :
    W.LSeries s if LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) s

/-! ## Tags of operations not declared in this module -/
