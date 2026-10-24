import Mathlib.LinearAlgebra.UnitaryGroup
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Trace
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.UnitaryGroup`

Mirror of `Mathlib.LinearAlgebra.UnitaryGroup` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.UnitaryGroup`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev Matrix.unitaryGroup.{u, v} (n : Type u) [DecidableEq n] [Fintype n] (α : Type v)
--|    [CommRing α] [StarRing α] : Submonoid (Matrix n n α)
--|   `Matrix.unitaryGroup n` is the group of `n` by `n` matrices where the star-transpose is the
--|   inverse.
-- total

--| instance Matrix.UnitaryGroup.coeMatrix.{u, v} {n : Type u} [DecidableEq n] [Fintype n]
--|    {α : Type v} [CommRing α] [StarRing α] :
--|    Coe (↥(Matrix.unitaryGroup n α)) (Matrix n n α)

--| instance Matrix.UnitaryGroup.coeFun.{u, v} {n : Type u} [DecidableEq n] [Fintype n]
--|    {α : Type v} [CommRing α] [StarRing α] :
--|    CoeFun ↥(Matrix.unitaryGroup n α) fun x ↦ n → n → α

--| def Matrix.UnitaryGroup.toLin'.{u, v} {n : Type u} [DecidableEq n] [Fintype n]
--|    {α : Type v} [CommRing α] [StarRing α] (A : ↥(Matrix.unitaryGroup n α)) :
--|    (n → α) →ₗ[α] n → α
--|   `Matrix.UnitaryGroup.toLin' A` is matrix multiplication of vectors by `A`, as a linear map.
--|
--|   After the group structure on `Matrix.unitaryGroup n` is defined, we show in
--|   `Matrix.UnitaryGroup.toLinearEquiv` that this gives a linear equivalence.
-- total

--| def Matrix.UnitaryGroup.toLinearEquiv.{u, v} {n : Type u} [DecidableEq n] [Fintype n]
--|    {α : Type v} [CommRing α] [StarRing α] (A : ↥(Matrix.unitaryGroup n α)) :
--|    (n → α) ≃ₗ[α] n → α
--|   `Matrix.unitaryGroup.toLinearEquiv A` is matrix multiplication of vectors by `A`, as a linear
--|   equivalence.
-- total

--| def Matrix.UnitaryGroup.toGL.{u, v} {n : Type u} [DecidableEq n] [Fintype n] {α : Type v}
--|    [CommRing α] [StarRing α] (A : ↥(Matrix.unitaryGroup n α)) :
--|    LinearMap.GeneralLinearGroup α (n → α)
--|   `Matrix.unitaryGroup.toGL` is the map from the unitary group to the general linear group
-- total

--| def Matrix.UnitaryGroup.embeddingGL.{u, v} {n : Type u} [DecidableEq n] [Fintype n]
--|    {α : Type v} [CommRing α] [StarRing α] :
--|    ↥(Matrix.unitaryGroup n α) →* LinearMap.GeneralLinearGroup α (n → α)
--|   `Matrix.unitaryGroup.embeddingGL` is the embedding from `Matrix.unitaryGroup n α` to
--|   `LinearMap.GeneralLinearGroup n α`.
-- total

--| def Matrix.UnitaryGroup.transpose.{u, v} {n : Type u} [DecidableEq n] [Fintype n]
--|    {α : Type v} [CommRing α] [StarRing α] (U : ↥(Matrix.unitaryGroup n α)) :
--|    ↥(Matrix.unitaryGroup n α)
--|   The transpose of a unitary matrix as a unitary matrix.
-- total

--| def Matrix.UnitaryGroup.map_star.{u, v} {n : Type u} [DecidableEq n] [Fintype n]
--|    {α : Type v} [CommRing α] [StarRing α] (U : ↥(Matrix.unitaryGroup n α)) :
--|    ↥(Matrix.unitaryGroup n α)
--|   The `Matrix.map star` of a unitary matrix (i.e., taking the `star` of each element in the
--|   matrix) as a unitary matrix.
-- total

--| def Matrix.specialUnitaryGroup.{u, v} (n : Type u) [DecidableEq n] [Fintype n]
--|    (α : Type v) [CommRing α] [StarRing α] : Submonoid (Matrix n n α)
--|   `Matrix.specialUnitaryGroup` is the group of unitary `n` by `n` matrices where the determinant
--|   is 1. (This definition is only correct if 2 is invertible.)
-- Questionable: the docstring says "This definition is only correct if 2 is
-- invertible", but `det = 1` is the usual definition of `SU` in every characteristic.
declare_well_defined (n : Type*) [DecidableEq n] [Fintype n] (α : Type*) [CommRing α]
    [StarRing α] :
  Matrix.specialUnitaryGroup n α if IsUnit (2 : α)

--| instance Matrix.instStarMulSubtypeMemSubmonoidSpecialUnitaryGroup.{u, v} {n : Type u}
--|    [DecidableEq n] [Fintype n] {α : Type v} [CommRing α] [StarRing α] :
--|    StarMul ↥(Matrix.specialUnitaryGroup n α)

--| instance Matrix.instInvSubtypeMemSubmonoidSpecialUnitaryGroup.{u, v} {n : Type u}
--|    [DecidableEq n] [Fintype n] {α : Type v} [CommRing α] [StarRing α] :
--|    Inv ↥(Matrix.specialUnitaryGroup n α)

--| instance Matrix.instGroupSubtypeMemSubmonoidSpecialUnitaryGroup.{u, v} {n : Type u}
--|    [DecidableEq n] [Fintype n] {α : Type v} [CommRing α] [StarRing α] :
--|    Group ↥(Matrix.specialUnitaryGroup n α)

--| abbrev Matrix.orthogonalGroup.{u, v} (n : Type u) [DecidableEq n] [Fintype n] (R : Type v)
--|    [CommRing R] : Submonoid (Matrix n n R)
--|   `Matrix.orthogonalGroup n` is the group of `n` by `n` matrices where the transpose is the
--|   inverse.
-- total

--| abbrev Matrix.specialOrthogonalGroup.{u, v} (n : Type u) [DecidableEq n] [Fintype n]
--|    (R : Type v) [CommRing R] : Submonoid (Matrix n n R)
--|   `Matrix.specialOrthogonalGroup n` is the group of orthogonal `n` by `n` where the determinant
--|   is one. (This definition is only correct if 2 is invertible.)
-- The docstring: "This definition is only correct if 2 is invertible." (In characteristic
-- 2, `det A = ±1 = 1` for every orthogonal `A`, so this is the whole orthogonal group.)
declare_well_defined (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R] :
  Matrix.specialOrthogonalGroup n R if IsUnit (2 : R)

/-! ## Tags of operations not declared in this module -/
