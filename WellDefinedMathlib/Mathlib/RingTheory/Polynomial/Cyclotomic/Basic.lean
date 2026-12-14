module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import WellDefinedMathlib.Mathlib.RingTheory.AlgebraicIndependent.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`

The tags that can first be stated in `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Polynomial.cyclotomic.{u_1} (n : ℕ) (R : Type u_1) [Ring R] : Polynomial R
--|   The `n`-th cyclotomic polynomial with coefficients in `R`.
-- Questionable: `cyclotomic 0 R = 1` is a separate case of the definition, undocumented;
-- `∏ d ∈ n.divisors, cyclotomic d R = X ^ n - 1` fails for `n = 0`.
declare_well_defined (n : ℕ) (R : Type*) [Ring R] : Polynomial.cyclotomic n R if n ≠ 0

/-! ## Tags of operations not declared in this module -/
