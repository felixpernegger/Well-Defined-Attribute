module

public import Mathlib.Data.Matrix.Mul
import all Mathlib.Data.Matrix.Mul
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Matrix.Mul`

Mirror of `Mathlib.Data.Matrix.Mul` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Matrix.Mul`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def dotProduct.{v, u_2} {m : Type u_2} {α : Type v} [Fintype m] [Mul α] [AddCommMonoid α]
--|    (v w : m → α) : α
--|   `dotProduct v w` is the sum of the entrywise products `v i * w i`.
--|
--|   See also `dotProductEquiv`.
-- `0` over an empty index type is the empty sum.
-- total

--| instance Matrix.instHMulOfFintypeOfMulOfAddCommMonoid.{v, u_1, u_2, u_3} {l : Type u_1}
--|    {m : Type u_2} {n : Type u_3} {α : Type v} [Fintype m] [Mul α] [AddCommMonoid α] :
--|    HMul (Matrix l m α) (Matrix m n α) (Matrix l n α)

--| instance Matrix.instMulOfFintypeOfAddCommMonoid.{v, u_3} {n : Type u_3} {α : Type v}
--|    [Fintype n] [Mul α] [AddCommMonoid α] : Mul (Matrix n n α)

--| instance Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid.{v, u_3} {n : Type u_3}
--|    {α : Type v} [Fintype n] [DecidableEq n] [MulOne α] [AddCommMonoid α] :
--|    MulOne (Matrix n n α)

--| instance Matrix.nonUnitalNonAssocSemiring.{v, u_3} {n : Type u_3} {α : Type v}
--|    [NonUnitalNonAssocSemiring α] [Fintype n] : NonUnitalNonAssocSemiring (Matrix n n α)

--| def Matrix.addMonoidHomMulLeft.{v, u_1, u_2, u_3} {l : Type u_1} {m : Type u_2}
--|    {n : Type u_3} {α : Type v} [NonUnitalNonAssocSemiring α] [Fintype m]
--|    (M : Matrix l m α) : Matrix m n α →+ Matrix l n α
--|   Left multiplication by a matrix, as an `AddMonoidHom` from matrices to matrices.
-- total

--| def Matrix.addMonoidHomMulRight.{v, u_1, u_2, u_3} {l : Type u_1} {m : Type u_2}
--|    {n : Type u_3} {α : Type v} [NonUnitalNonAssocSemiring α] [Fintype m]
--|    (M : Matrix m n α) : Matrix l m α →+ Matrix l n α
--|   Right multiplication by a matrix, as an `AddMonoidHom` from matrices to matrices.
-- total

--| instance Matrix.nonAssocSemiring.{v, u_3} {n : Type u_3} {α : Type v} [NonAssocSemiring α]
--|    [Fintype n] [DecidableEq n] : NonAssocSemiring (Matrix n n α)

--| instance Matrix.nonUnitalSemiring.{v, u_3} {n : Type u_3} {α : Type v} [NonUnitalSemiring α]
--|    [Fintype n] : NonUnitalSemiring (Matrix n n α)

--| instance Matrix.semiring.{v, u_3} {n : Type u_3} {α : Type v} [Semiring α] [Fintype n]
--|    [DecidableEq n] : Semiring (Matrix n n α)

--| instance Matrix.nonUnitalNonAssocRing.{v, u_3} {n : Type u_3} {α : Type v}
--|    [NonUnitalNonAssocRing α] [Fintype n] : NonUnitalNonAssocRing (Matrix n n α)

--| instance Matrix.instNonUnitalRing.{v, u_3} {n : Type u_3} {α : Type v} [Fintype n]
--|    [NonUnitalRing α] : NonUnitalRing (Matrix n n α)

--| instance Matrix.instNonAssocRing.{v, u_3} {n : Type u_3} {α : Type v} [Fintype n]
--|    [DecidableEq n] [NonAssocRing α] : NonAssocRing (Matrix n n α)

--| instance Matrix.instRing.{v, u_3} {n : Type u_3} {α : Type v} [Fintype n] [DecidableEq n]
--|    [Ring α] : Ring (Matrix n n α)

--| def Matrix.vecMulVec.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [Mul α]
--|    (w : m → α) (v : n → α) : Matrix m n α
--|   For two vectors `w` and `v`, `vecMulVec w v i j` is defined to be `w i * v j`. Put another
--|   way, `vecMulVec w v` is exactly `replicateCol ι w * replicateRow ι v` for `Unique ι`; see
--|   `vecMulVec_eq`.
-- total

--| def Matrix.mulVec.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [NonUnitalNonAssocSemiring α] [Fintype n] (M : Matrix m n α) (v : n → α) : m → α
--|   `M *ᵥ v` (notation for `mulVec M v`) is the matrix-vector product of matrix `M` and vector
--|   `v`, where `v` is seen as a column vector.
--|
--|   The notation has precedence 73, which comes immediately before ` ⬝ᵥ ` for `dotProduct`, so
--|   that `A *ᵥ v ⬝ᵥ B *ᵥ w` is parsed as `(A *ᵥ v) ⬝ᵥ (B *ᵥ w)`.
-- total

--| def Matrix.vecMul.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [NonUnitalNonAssocSemiring α] [Fintype m] (v : m → α) (M : Matrix m n α) : n → α
--|   `v ᵥ* M` (notation for `vecMul v M`) is the vector-matrix product of vector `v` and matrix
--|   `M`, where `v` is seen as a row vector.
--|
--|   The notation has precedence 73, which comes immediately before ` ⬝ᵥ ` for `dotProduct`, so
--|   that `v ᵥ* A ⬝ᵥ w ᵥ* B` is parsed as `(v ᵥ* A) ⬝ᵥ (w ᵥ* B)`.
-- total

--| def Matrix.mulVec.addMonoidHomLeft.{v, u_2, u_3} {m : Type u_2} {n : Type u_3}
--|    {α : Type v} [NonUnitalNonAssocSemiring α] [Fintype n] (v : n → α) :
--|    Matrix m n α →+ m → α
--|   Left multiplication by a matrix, as an `AddMonoidHom` from vectors to vectors.
-- total

/-! ## Tags of operations not declared in this module -/
