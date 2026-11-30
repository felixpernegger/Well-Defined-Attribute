module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import WellDefinedMathlib.Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import WellDefinedMathlib.Mathlib.NumberTheory.LSeries.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Inverse
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Inertia
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Ramification
public import WellDefinedMathlib.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction`

Mirror of `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.EllipticCurve.LFunction`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def WeierstrassCurve.localPolynomial.{u_1, u_2} (R : Type u_1) [CommRing R] [IsDomain R]
--|    [IsDiscreteValuationRing R] {K : Type u_2} [Field K] [Algebra R K]
--|    [IsFractionRing R K] (W : WeierstrassCurve K) : Polynomial ℤ
--|   The local polynomial associated to a Weierstrass curve `W` over a nonarchimedean local field.
--|   In the case of good reduction it is given by `1 - a T + q T ^ 2` where `q` is the cardinality
--|   of the residue field `κ` and `a = q + 1 - |W(κ)|`. Note that `q` (and also `|W(κ)|`) is
--|   defined via `Nat.card`, so `q` has junk value `0` when the residue field is infinite.
declare_well_defined (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    W.localPolynomial R if Finite (IsLocalRing.ResidueField R) by
  · have : Finite (IsLocalRing.ResidueField R) := h_wd
    let f : (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine.Point →
        Option (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R) := fun P =>
      match P with
      | .zero => none
      | .some (x := x) (y := y) _ => some (x, y)
    refine Finite.of_injective f ?_
    rintro (_ | ⟨hP⟩) (_ | ⟨hQ⟩) h <;> simp_all [f]

--| def WeierstrassCurve.localPowerSeries.{u_1, u_2} (R : Type u_1) [CommRing R] [IsDomain R]
--|    [IsDiscreteValuationRing R] {K : Type u_2} [Field K] [Algebra R K]
--|    [IsFractionRing R K] (W : WeierstrassCurve K) : PowerSeries ℤ
--|   The local power series associated to a Weierstrass curve over a nonarchimedean local field.
-- Inherits the junk `q = Nat.card κ = 0` of `localPolynomial` for infinite residue fields.
declare_well_defined (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    W.localPowerSeries R if Finite (IsLocalRing.ResidueField R) by
  · simp only [WeierstrassCurve.localPolynomial]
    split_ifs <;> simp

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
declare_well_defined {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (s : ℂ) :
    W.LSeries s if LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) s by
  · exact h_wd

/-! ## Tags of operations not declared in this module -/
