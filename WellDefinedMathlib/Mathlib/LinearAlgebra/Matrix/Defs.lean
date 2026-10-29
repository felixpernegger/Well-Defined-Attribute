module

public import Mathlib.LinearAlgebra.Matrix.Defs
import all Mathlib.LinearAlgebra.Matrix.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.Defs`

Mirror of `Mathlib.LinearAlgebra.Matrix.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Matrix.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.{u, u', v} (m : Type u) (n : Type u') (α : Type v) : Type (max u u' v)
--|   `Matrix m n R` is the type of matrices with entries in `R`, whose rows are indexed by `m` and
--|   whose columns are indexed by `n`.
-- total

--| def Matrix.of.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} :
--|    (m → n → α) ≃ Matrix m n α
--|   Cast a function into a matrix.
--|
--|   The two sides of the equivalence are definitionally equal types. We want to use an explicit
--|   cast to distinguish the types because `Matrix` has different instances to pi types (such as
--|   `Pi.mul`, which performs elementwise multiplication, vs `Matrix.mul`).
--|
--|   If you are defining a matrix, in terms of its entries, use `of (fun i j ↦ _)`. The purpose of
--|   …
-- total

--| def Matrix.ofArray.{u_5} {R : Type u_5} {m n : ℕ} (A : Array R) (hA : A.size = m * n) :
--|    Matrix (Fin m) (Fin n) R
--|   Construct a matrix from an array in row-major ordering.
-- total

--| def Matrix.map.{v, w, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} {β : Type w}
--|    (M : Matrix m n α) (f : α → β) : Matrix m n β
--|   `M.map f` is the matrix obtained by applying `f` to each entry of the matrix `M`.
--|
--|   This is available in bundled forms as:
--|   * `AddMonoidHom.mapMatrix`
--|   * `LinearMap.mapMatrix`
--|   * `RingHom.mapMatrix`
--|   * `AlgHom.mapMatrix`
--|   …
-- total

--| def Matrix.transpose.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    (M : Matrix m n α) : Matrix n m α
--|   The transpose of a matrix.
--|
--|   This is available in bundled forms as:
--|   * `Matrix.transposeAddEquiv`
--|   * `Matrix.transposeLinearEquiv`
--|   * `Matrix.transposeRingEquiv`
--|   * `Matrix.transposeAlgEquiv`
--|   …
-- total

--| instance Matrix.add.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [Add α] :
--|    Add (Matrix m n α)

--| instance Matrix.smul.{v, u_2, u_3, u_5} {m : Type u_2} {n : Type u_3} {R : Type u_5}
--|    {α : Type v} [SMul R α] : SMul R (Matrix m n α)

--| instance Matrix.addSemigroup.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddSemigroup α] : AddSemigroup (Matrix m n α)

--| instance Matrix.addCommSemigroup.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddCommSemigroup α] : AddCommSemigroup (Matrix m n α)

--| instance Matrix.zero.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [Zero α] :
--|    Zero (Matrix m n α)

--| instance Matrix.addZeroClass.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddZeroClass α] : AddZeroClass (Matrix m n α)

--| instance Matrix.addMonoid.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddMonoid α] : AddMonoid (Matrix m n α)

--| instance Matrix.addCommMonoid.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddCommMonoid α] : AddCommMonoid (Matrix m n α)

--| instance Matrix.neg.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [Neg α] :
--|    Neg (Matrix m n α)

--| instance Matrix.involutiveNeg.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [InvolutiveNeg α] : InvolutiveNeg (Matrix m n α)

--| instance Matrix.sub.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [Sub α] :
--|    Sub (Matrix m n α)

--| instance Matrix.addGroup.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddGroup α] : AddGroup (Matrix m n α)

--| instance Matrix.addCommGroup.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddCommGroup α] : AddCommGroup (Matrix m n α)

--| instance Matrix.unique.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [Unique α] :
--|    Unique (Matrix m n α)

--| instance Matrix.mulAction.{v, u_2, u_3, u_5} {m : Type u_2} {n : Type u_3} {R : Type u_5}
--|    {α : Type v} [Monoid R] [MulAction R α] : MulAction R (Matrix m n α)

--| instance Matrix.distribMulAction.{v, u_2, u_3, u_5} {m : Type u_2} {n : Type u_3}
--|    {R : Type u_5} {α : Type v} [Monoid R] [AddMonoid α] [DistribMulAction R α] :
--|    DistribMulAction R (Matrix m n α)

--| instance Matrix.module.{v, u_2, u_3, u_5} {m : Type u_2} {n : Type u_3} {R : Type u_5}
--|    {α : Type v} [Semiring R] [AddCommMonoid α] [Module R α] : Module R (Matrix m n α)

--| instance Matrix.instAddCommMagma.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddCommMagma α] : AddCommMagma (Matrix m n α)

--| instance Matrix.instAddLeftCancelSemigroup.{v, u_2, u_3} {m : Type u_2} {n : Type u_3}
--|    {α : Type v} [AddLeftCancelSemigroup α] : AddLeftCancelSemigroup (Matrix m n α)

--| instance Matrix.instAddRightCancelSemigroup.{v, u_2, u_3} {m : Type u_2} {n : Type u_3}
--|    {α : Type v} [AddRightCancelSemigroup α] : AddRightCancelSemigroup (Matrix m n α)

--| instance Matrix.instAddLeftCancelMonoid.{v, u_2, u_3} {m : Type u_2} {n : Type u_3}
--|    {α : Type v} [AddLeftCancelMonoid α] : AddLeftCancelMonoid (Matrix m n α)

--| instance Matrix.instAddRightCancelMonoid.{v, u_2, u_3} {m : Type u_2} {n : Type u_3}
--|    {α : Type v} [AddRightCancelMonoid α] : AddRightCancelMonoid (Matrix m n α)

--| instance Matrix.instAddCancelMonoid.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    [AddCancelMonoid α] : AddCancelMonoid (Matrix m n α)

--| instance Matrix.instAddCancelCommMonoid.{v, u_2, u_3} {m : Type u_2} {n : Type u_3}
--|    {α : Type v} [AddCancelCommMonoid α] : AddCancelCommMonoid (Matrix m n α)

--| def Matrix.ofAddEquiv.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [Add α] :
--|    (m → n → α) ≃+ Matrix m n α
--|   This is `Matrix.of` bundled as an additive equivalence.
-- total

--| def Matrix.submatrix.{v, u_1, u_2, u_3, u_4} {l : Type u_1} {m : Type u_2} {n : Type u_3}
--|    {o : Type u_4} {α : Type v} (A : Matrix m n α) (r : l → m) (c : o → n) :
--|    Matrix l o α
--|   Given maps `(r : l → m)` and `(c : o → n)` reindexing the rows and columns of a matrix `M :
--|   Matrix m n α`, the matrix `M.submatrix r c : Matrix l o α` is defined by `(M.submatrix r c) i
--|   j = M (r i) (c j)` for `(i,j) : l × o`. Note that the total number of row and columns does not
--|   have to be preserved.
-- total

--| def Matrix.reindex.{v, u_1, u_2, u_3, u_4} {l : Type u_1} {m : Type u_2} {n : Type u_3}
--|    {o : Type u_4} {α : Type v} (eₘ : m ≃ l) (eₙ : n ≃ o) : Matrix m n α ≃ Matrix l o α
--|   The natural map that reindexes a matrix's rows and columns with equivalent types is an
--|   equivalence.
-- total

--| abbrev Matrix.subLeft.{v} {α : Type v} {m l r : ℕ} (A : Matrix (Fin m) (Fin (l + r)) α) :
--|    Matrix (Fin m) (Fin l) α
--|   The left `n × l` part of an `n × (l+r)` matrix.
-- total

--| abbrev Matrix.subRight.{v} {α : Type v} {m l r : ℕ} (A : Matrix (Fin m) (Fin (l + r)) α) :
--|    Matrix (Fin m) (Fin r) α
--|   The right `n × r` part of an `n × (l+r)` matrix.
-- total

--| abbrev Matrix.subUp.{v} {α : Type v} {d u n : ℕ} (A : Matrix (Fin (u + d)) (Fin n) α) :
--|    Matrix (Fin u) (Fin n) α
--|   The top `u × n` part of a `(u+d) × n` matrix.
-- total

--| abbrev Matrix.subDown.{v} {α : Type v} {d u n : ℕ} (A : Matrix (Fin (u + d)) (Fin n) α) :
--|    Matrix (Fin d) (Fin n) α
--|   The bottom `d × n` part of a `(u+d) × n` matrix.
-- total

--| abbrev Matrix.subUpRight.{v} {α : Type v} {d u l r : ℕ}
--|    (A : Matrix (Fin (u + d)) (Fin (l + r)) α) : Matrix (Fin u) (Fin r) α
--|   The top-right `u × r` part of a `(u+d) × (l+r)` matrix.
-- total

--| abbrev Matrix.subDownRight.{v} {α : Type v} {d u l r : ℕ}
--|    (A : Matrix (Fin (u + d)) (Fin (l + r)) α) : Matrix (Fin d) (Fin r) α
--|   The bottom-right `d × r` part of a `(u+d) × (l+r)` matrix.
-- total

--| abbrev Matrix.subUpLeft.{v} {α : Type v} {d u l r : ℕ}
--|    (A : Matrix (Fin (u + d)) (Fin (l + r)) α) : Matrix (Fin u) (Fin l) α
--|   The top-left `u × l` part of a `(u+d) × (l+r)` matrix.
-- total

--| abbrev Matrix.subDownLeft.{v} {α : Type v} {d u l r : ℕ}
--|    (A : Matrix (Fin (u + d)) (Fin (l + r)) α) : Matrix (Fin d) (Fin l) α
--|   The bottom-left `d × l` part of a `(u+d) × (l+r)` matrix.
-- total

--| def Matrix.row.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    (A : Matrix m n α) : m → n → α
--|   For an `m × n` `α`-matrix `A`, `A.row i` is the `i`th row of `A` as a vector in `n → α`.
--|   `A.row` is defeq to `A`, but explicitly refers to the 'row function' of `A` while avoiding
--|   defeq abuse and noisy eta-expansions, such as in expressions like `Set.Injective A.row` and
--|   `Set.range A.row`. (Note 2025-04-07 : the identifier `Matrix.row` used to refer to a matrix
--|   with all rows equal; this is now called `Matrix.replicateRow`)
-- total

--| def Matrix.col.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v}
--|    (A : Matrix m n α) : n → m → α
--|   For an `m × n` `α`-matrix `A`, `A.col j` is the `j`th column of `A` as a vector in `m → α`.
--|   `A.col` is defeq to `Aᵀ`, but refers to the 'column function' of `A` while avoiding defeq
--|   abuse and noisy eta-expansions (and without the simplifier unfolding transposes) in
--|   expressions like `Set.Injective A.col` and `Set.range A.col`. (Note 2025-04-07 : the
--|   identifier `Matrix.col` used to refer to a matrix with all columns equal; this is now called
--|   `Matrix.replicateCol`)
-- total

--| def Set.matrix.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} (S : Set α) :
--|    Set (Matrix m n α)
--|   Given a set `S`, `S.matrix` is the set of matrices `M` all of whose entries `M i j` belong to
--|   `S`.
-- total

/-! ## Tags of operations not declared in this module -/
