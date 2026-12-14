module

public import Mathlib.Algebra.Order.Ring.StandardPart
import all Mathlib.Algebra.Order.Ring.StandardPart
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Order.Archimedean.Class
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Ring.StandardPart`

The tags that can first be stated in `Mathlib.Algebra.Order.Ring.StandardPart` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ArchimedeanClass.stdPart.{u_1} {K : Type u_1} [LinearOrder K] [Field K]
--|    [IsOrderedRing K] (x : K) : ℝ
--|   The standard part of a `FiniteElement` is the unique real number with an infinitesimal
--|   difference.
--|
--|   For any infinite inputs, this function outputs a junk value of 0.
declare_well_defined {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] (x : K) :
    ArchimedeanClass.stdPart x if 0 ≤ ArchimedeanClass.mk x

/-! ## Tags of operations not declared in this module -/
