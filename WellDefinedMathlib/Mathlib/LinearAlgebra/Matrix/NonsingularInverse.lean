module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Trace
public import WellDefinedMathlib.Mathlib.RingTheory.Jacobson.Radical
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`

Mirror of `Mathlib.LinearAlgebra.Matrix.NonsingularInverse` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.Matrix.NonsingularInverse`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.invertibleOfDetInvertible.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A : Matrix n n α) [Invertible A.det] : Invertible A
--|   If `A.det` has a constructive inverse, produce one for `A`.
-- total

--| def Matrix.detInvertibleOfLeftInverse.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A B : Matrix n n α) (h : B * A = 1) : Invertible A.det
--|   `A.det` is invertible if `A` has a left inverse.
-- total

--| def Matrix.detInvertibleOfRightInverse.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A B : Matrix n n α) (h : A * B = 1) : Invertible A.det
--|   `A.det` is invertible if `A` has a right inverse.
-- total

--| def Matrix.detInvertibleOfInvertible.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A : Matrix n n α) [Invertible A] : Invertible A.det
--|   If `A` has a constructive inverse, produce one for `A.det`.
-- total

--| def Matrix.invertibleEquivDetInvertible.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A : Matrix n n α) : Invertible A ≃ Invertible A.det
--|   Together `Matrix.detInvertibleOfInvertible` and `Matrix.invertibleOfDetInvertible` form an
--|   equivalence, although both sides of the equiv are subsingleton anyway.
-- total

--| def Matrix.unitOfDetInvertible.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A : Matrix n n α) [Invertible A.det] : (Matrix n n α)ˣ
--|   Given a proof that `A.det` has a constructive inverse, lift `A` to `(Matrix n n α)ˣ`
-- total

--| instance Matrix.inv.{u', v} {n : Type u'} {α : Type v} [Fintype n] [DecidableEq n]
--|    [CommRing α] : Inv (Matrix n n α)
-- Questionable: stated convention, `A⁻¹ = 0` if `A` is not invertible (`Matrix.inv`,
-- `Matrix.nonsing_inv_apply_not_isUnit`).
declare_well_defined {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (A : Matrix n n α) : A⁻¹ if IsUnit A.det

--| instance Matrix.instInvertibleInv.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A : Matrix n n α) [Invertible A] : Invertible A⁻¹
-- total

--| def Matrix.invertibleOfIsUnitDet.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (A : Matrix n n α) (h : IsUnit A.det) : Invertible A
--|   A version of `Matrix.invertibleOfDetInvertible` with the inverse defeq to `A⁻¹` that is
--|   therefore noncomputable.
-- total

--| def Matrix.nonsingInvUnit.{u', v} {n : Type u'} {α : Type v} [Fintype n] [DecidableEq n]
--|    [CommRing α] (A : Matrix n n α) (h : IsUnit A.det) : (Matrix n n α)ˣ
--|   A version of `Matrix.unitOfDetInvertible` with the inverse defeq to `A⁻¹` that is therefore
--|   noncomputable.
-- total

--| instance Matrix.instInvOneClass.{u', v} {n : Type u'} {α : Type v} [Fintype n] [DecidableEq n]
--|    [CommRing α] : InvOneClass (Matrix n n α)
-- total

--| def Matrix.diagonalInvertible.{u', u_2} {n : Type u'} [Fintype n] [DecidableEq n]
--|    {α : Type u_2} [NonAssocSemiring α] (v : n → α) [Invertible v] :
--|    Invertible (Matrix.diagonal v)
--|   `diagonal v` is invertible if `v` is
-- total

--| def Matrix.invertibleOfDiagonalInvertible.{u', v} {n : Type u'} {α : Type v} [Fintype n]
--|    [DecidableEq n] [CommRing α] (v : n → α) [Invertible (Matrix.diagonal v)] :
--|    Invertible v
--|   `v` is invertible if `diagonal v` is
-- total

--| def Matrix.diagonalInvertibleEquivInvertible.{u', v} {n : Type u'} {α : Type v}
--|    [Fintype n] [DecidableEq n] [CommRing α] (v : n → α) :
--|    Invertible (Matrix.diagonal v) ≃ Invertible v
--|   Together `Matrix.diagonalInvertible` and `Matrix.invertibleOfDiagonalInvertible` form an
--|   equivalence, although both sides of the equiv are subsingleton anyway.
-- total

--| def Matrix.submatrixEquivInvertible.{u, u', v} {m : Type u} {n : Type u'} {α : Type v}
--|    [Fintype n] [DecidableEq n] [CommRing α] [Fintype m] [DecidableEq m]
--|    (A : Matrix m m α) (e₁ e₂ : n ≃ m) [Invertible A] : Invertible (A.submatrix ⇑e₁ ⇑e₂)
--|   `A.submatrix e₁ e₂` is invertible if `A` is
-- total

--| def Matrix.invertibleOfSubmatrixEquivInvertible.{u, u', v} {m : Type u} {n : Type u'}
--|    {α : Type v} [Fintype n] [DecidableEq n] [CommRing α] [Fintype m] [DecidableEq m]
--|    (A : Matrix m m α) (e₁ e₂ : n ≃ m) [Invertible (A.submatrix ⇑e₁ ⇑e₂)] : Invertible A
--|   `A` is invertible if `A.submatrix e₁ e₂` is
-- total

--| def Matrix.submatrixEquivInvertibleEquivInvertible.{u, u', v} {m : Type u} {n : Type u'}
--|    {α : Type v} [Fintype n] [DecidableEq n] [CommRing α] [Fintype m] [DecidableEq m]
--|    (A : Matrix m m α) (e₁ e₂ : n ≃ m) : Invertible (A.submatrix ⇑e₁ ⇑e₂) ≃ Invertible A
--|   Together `Matrix.submatrixEquivInvertible` and `Matrix.invertibleOfSubmatrixEquivInvertible`
--|   form an equivalence, although both sides of the equiv are subsingleton anyway.
-- total

/-! ## Tags of operations not declared in this module -/
