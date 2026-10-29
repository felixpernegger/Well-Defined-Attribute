module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
import all Mathlib.NumberTheory.NumberField.DedekindZeta
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.NumberTheory.LSeries.Basic
public import WellDefinedMathlib.Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.DedekindZeta`

Mirror of `Mathlib.NumberTheory.NumberField.DedekindZeta` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.NumberField.DedekindZeta`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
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

--| def NumberField.dedekindZeta_residue.{u_1} (K : Type u_1) [Field K] [NumberField K] : ℝ
--|   The value of the residue at `s = 1` of the Dedekind zeta function, see
--|   `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`.
-- total

/-! ## Tags of operations not declared in this module -/
