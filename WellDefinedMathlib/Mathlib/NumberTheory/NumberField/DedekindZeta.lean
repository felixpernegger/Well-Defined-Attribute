module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Base
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral
public import WellDefinedMathlib.Mathlib.NumberTheory.LSeries.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Inertia
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Ramification
public import WellDefinedMathlib.Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import WellDefinedMathlib.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.DedekindZeta`

The tags that can first be stated in `Mathlib.NumberTheory.NumberField.DedekindZeta` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def NumberField.dedekindZeta.{u_1} (K : Type u_1) [Field K] [NumberField K] (s : ℂ) : ℂ
--|   The Dedekind zeta function of a number field. It is defined as the `L`-series with
--|   coefficients the number of integral ideals of norm `n`.
-- `LSeries` is a `tsum`: `0` where the Dirichlet series does not converge (no analytic
-- continuation), as `WeierstrassCurve.LSeries`; the abscissa of convergence is `1`.
-- trusted: hard, needs summability of the ideal-counting Dirichlet series for `1 < re s`
declare_well_defined trusted {K : Type*} [Field K] [NumberField K] (s : ℂ) :
  NumberField.dedekindZeta K s if 1 < s.re

/-! ## Tags of operations not declared in this module -/
