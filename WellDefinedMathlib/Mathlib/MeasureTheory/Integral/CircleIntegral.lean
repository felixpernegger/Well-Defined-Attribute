module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import all Mathlib.MeasureTheory.Integral.CircleIntegral
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.CircleIntegral`

Mirror of `Mathlib.MeasureTheory.Integral.CircleIntegral` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Integral.CircleIntegral`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def CircleIntegrable.{u_1} {E : Type u_1} [NormedAddCommGroup E] (f : ℂ → E) (c : ℂ)
--|    (R : ℝ) : Prop
--|   We say that a function `f : ℂ → E` is integrable on the circle with center `c` and radius `R`
--|   if the function `f ∘ circleMap c R` is integrable on `[0, 2π]`.
--|
--|   Note that the actual function used in the definition of `circleIntegral` is `(deriv (circleMap
--|   c R) θ) • f (circleMap c R θ)`. Integrability of this function is equivalent to integrability
--|   of `f ∘ circleMap c R` whenever `R ≠ 0`.
-- total

--| def circleIntegral.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E]
--|    (f : ℂ → E) (c : ℂ) (R : ℝ) : E
--|   Definition for $\oint_{|z-c|=R} f(z)\,dz$
-- An interval integral: junk `0` if `f` is not circle integrable (`integral_undef`,
-- `integral_sub_zpow_of_undef`) or `E` is not complete, as `Real.circleAverage`.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E)
    (c : ℂ)
    (R : ℝ) :
  circleIntegral f c R if [CompleteSpace E, CircleIntegrable f c R] by
  · exact Filter.Eventually.of_forall fun θ => (hasDerivAt_circleMap c R θ).differentiableAt
  · refine IntervalIntegrable.continuousOn_smul h_wd_2 ?_
    have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * Complex.I :=
      funext (deriv_circleMap c R)
    rw [this]
    exact Continuous.continuousOn (by fun_prop)

--| def cauchyPowerSeries.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E]
--|    (f : ℂ → E) (c : ℂ) (R : ℝ) : FormalMultilinearSeries ℂ ℂ E
--|   The power series that is equal to $\frac{1}{2πi}\sum_{n=0}^{\infty} \oint_{|z-c|=R}
--|   \left(\frac{w-c}{z - c}\right)^n \frac{1}{z-c}f(z)\,dz$ at `w - c`. The coefficients of this
--|   power series depend only on `f ∘ circleMap c R`, and the power series converges to `f w` if
--|   `f` is differentiable on the closed ball `Metric.closedBall c R` and `w` belongs to the
--|   corresponding open ball. For any circle integrable function `f`, this power series converges
--|   to the Cauchy integral for `f`.
-- Its coefficients are circle integrals of `(z - c)⁻¹ ^ (n + 1) • f z`, junk `0` as for
-- `circleIntegral` (for `R ≠ 0` they are circle integrable iff `f` is).
-- Questionable: `R ≠ 0`: for `R = 0` the series is `0` whatever `f` is (the integrand's junk
-- `0⁻¹` is integrated over a point), not a power series of `f`; Mathlib's results need `0 < R`.
-- trusted: false obligation, the body needs `z - c ≠ 0` for every `z`, not only on the circle
declare_well_defined trusted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E)
    (c : ℂ)
    (R : ℝ) :
  cauchyPowerSeries f c R if [R ≠ 0, CompleteSpace E, CircleIntegrable f c R]

/-! ## Tags of operations not declared in this module -/
