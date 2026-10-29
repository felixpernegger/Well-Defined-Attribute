module

public import Mathlib.Algebra.Order.Ring.StandardPart
import all Mathlib.Algebra.Order.Ring.StandardPart
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Order.Archimedean.Class
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Ring.StandardPart`

Mirror of `Mathlib.Algebra.Order.Ring.StandardPart` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Order.Ring.StandardPart`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ArchimedeanClass.FiniteElement.{u_1} (K : Type u_1) [LinearOrder K] [Field K]
--|    [IsOrderedRing K] : Type u_1
--|   The valuation subring of elements in non-negative Archimedean classes, i.e. elements bounded
--|   by some natural number.
-- total

--| instance ArchimedeanClass.instCommRingFiniteElement.{u_1} (K : Type u_1) [LinearOrder K]
--|    [Field K] [IsOrderedRing K] : CommRing (ArchimedeanClass.FiniteElement K)

--| instance ArchimedeanClass.instLinearOrderFiniteElement.{u_1} (K : Type u_1) [LinearOrder K]
--|    [Field K] [IsOrderedRing K] : LinearOrder (ArchimedeanClass.FiniteElement K)

--| def ArchimedeanClass.FiniteElement.mk.{u_1} {K : Type u_1} [LinearOrder K] [Field K]
--|    [IsOrderedRing K] (x : K) (h : 0 ≤ ArchimedeanClass.mk x) :
--|    ArchimedeanClass.FiniteElement K
--|   The constructor for `FiniteElement`.
-- total

--| instance ArchimedeanClass.FiniteElement.instRatCast.{u_1} {K : Type u_1} [LinearOrder K]
--|    [Field K] [IsOrderedRing K] : RatCast (ArchimedeanClass.FiniteElement K)

--| instance ArchimedeanClass.FiniteElement.instFloorRing.{u_1} {K : Type u_1} [LinearOrder K]
--|    [Field K] [IsOrderedRing K] : FloorRing (ArchimedeanClass.FiniteElement K)

--| def ArchimedeanClass.FiniteResidueField.{u_1} (K : Type u_1) [LinearOrder K] [Field K]
--|    [IsOrderedRing K] : Type u_1
--|   The residue field of `FiniteElement`. This quotient inherits an order from `K`, which makes it
--|   into a linearly ordered Archimedean field.
-- total

--| instance ArchimedeanClass.instFieldFiniteResidueField.{u_1} (K : Type u_1) [LinearOrder K]
--|    [Field K] [IsOrderedRing K] : Field (ArchimedeanClass.FiniteResidueField K)

--| instance ArchimedeanClass.FiniteResidueField.instLinearOrder.{u_1} {K : Type u_1}
--|    [LinearOrder K] [Field K] [IsOrderedRing K] :
--|    LinearOrder (ArchimedeanClass.FiniteResidueField K)

--| def ArchimedeanClass.FiniteResidueField.mk.{u_1} {K : Type u_1} [LinearOrder K] [Field K]
--|    [IsOrderedRing K] :
--|    ArchimedeanClass.FiniteElement K →+*o ArchimedeanClass.FiniteResidueField K
--|   The quotient map from finite elements on the field to the associated residue field.
-- total

--| def ArchimedeanClass.FiniteResidueField.ofArchimedean.{u_1, u_2} {K : Type u_1}
--|    [LinearOrder K] [Field K] [IsOrderedRing K] {R : Type u_2} [LinearOrder R]
--|    [CommRing R] [IsStrictOrderedRing R] [Archimedean R] (f : R →+*o K) :
--|    R →+*o ArchimedeanClass.FiniteResidueField K
--|   An embedding from an Archimedean field into `K` induces an embedding into `FiniteResidueField
--|   K`.
-- total

--| def ArchimedeanClass.stdPart.{u_1} {K : Type u_1} [LinearOrder K] [Field K]
--|    [IsOrderedRing K] (x : K) : ℝ
--|   The standard part of a `FiniteElement` is the unique real number with an infinitesimal
--|   difference.
--|
--|   For any infinite inputs, this function outputs a junk value of 0.
declare_well_defined {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] (x : K) :
    ArchimedeanClass.stdPart x if 0 ≤ ArchimedeanClass.mk x

/-! ## Tags of operations not declared in this module -/
