module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LineDeriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Convolution
public import WellDefinedMathlib.Mathlib.Analysis.Fourier.AddCircle
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral
public import WellDefinedMathlib.Mathlib.NumberTheory.LSeries.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LSeries.RiemannZeta`

The tags that can first be stated in `Mathlib.NumberTheory.LSeries.RiemannZeta` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def completedRiemannZeta (s : ℂ) : ℂ
--|   The completed Riemann zeta function, `Λ(s)`, which satisfies `Λ(s) = π ^ (-s / 2) Γ(s / 2)
--|   ζ(s)` (up to a minor correction at `s = 0`).
-- `Λ` has poles at `0` and `1`.
declare_well_defined (s : ℂ) : completedRiemannZeta s if [s ≠ 0, s ≠ 1]

--| def riemannZeta (a : ℂ) : ℂ
--|   The Riemann zeta function `ζ(s)`.
declare_well_defined (s : ℂ) : riemannZeta s if s ≠ 1

/-! ## Tags of operations not declared in this module -/
