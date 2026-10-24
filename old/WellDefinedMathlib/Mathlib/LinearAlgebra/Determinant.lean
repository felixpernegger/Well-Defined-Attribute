import Mathlib.LinearAlgebra.Determinant
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Trace
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Determinant`

Mirror of `Mathlib.LinearAlgebra.Determinant` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Determinant`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def equivOfPiLEquivPi.{u_6, u_7, u_8} {m : Type u_6} {n : Type u_7} {R : Type u_8}
--|    [Finite m] [Finite n] [CommRing R] [Nontrivial R] (e : (m → R) ≃ₗ[R] n → R) : m ≃ n
--|   If `R^m` and `R^n` are linearly equivalent, then `m` and `n` are also equivalent.
-- total

--| def Matrix.indexEquivOfInv.{u_5, u_6, u_7} {A : Type u_5} [CommRing A] {m : Type u_6}
--|    {n : Type u_7} [Fintype m] [Fintype n] [Nontrivial A] [DecidableEq m]
--|    [DecidableEq n] {M : Matrix m n A} {M' : Matrix n m A} (hMM' : M * M' = 1)
--|    (hM'M : M' * M = 1) : m ≃ n
--|   If `M` and `M'` are each other's inverse matrices, they are square matrices up to equivalence
--|   of types.
-- total

--| def LinearMap.detAux.{u_7, u_8, u_9} {M : Type u_7} [AddCommGroup M] {ι : Type u_8}
--|    [DecidableEq ι] [Fintype ι] {A : Type u_9} [CommRing A] [Module A M] :
--|    Trunc (Module.Basis ι A M) → (M →ₗ[A] M) →* A
--|   The determinant of an endomorphism given a basis.
--|
--|   See `LinearMap.det` for a version that populates the basis non-computably.
--|
--|   Although the `Trunc (Basis ι A M)` parameter makes it slightly more convenient to switch
--|   bases, there is no good way to generalize over universe parameters, so we can't fully state in
--|   `detAux`'s type that it does not depend on the choice of basis. Instead you can use the
--|   `detAux_def''` lemma, or avoid mentioning a basis at all using `LinearMap.det`.
-- skip: implementation detail of `LinearMap.det`

--| def LinearMap.det.{u_7, u_8} {M : Type u_7} [AddCommGroup M] {A : Type u_8} [CommRing A]
--|    [Module A M] : (M →ₗ[A] M) →* A
--|   The determinant of an endomorphism independent of basis.
--|
--|   If there is no finite basis on `M`, the result is `1` instead.
-- Questionable: the docstring documents `1` "if there is no finite basis on `M`"
-- (`det_eq_one_of_not_module_finite`); there is no determinant then.
declare_well_defined {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    (f : M →ₗ[A] M) :
  LinearMap.det f if [Module.Free A M, Module.Finite A M]

--| def LinearEquiv.det.{u_1, u_2} {R : Type u_1} [CommRing R] {M : Type u_2} [AddCommGroup M]
--|    [Module R M] : (M ≃ₗ[R] M) →* Rˣ
--|   On a `LinearEquiv`, the domain of `LinearMap.det` can be promoted to `Rˣ`.
-- Questionable: inherits the documented `1` of `LinearMap.det` without a finite basis.
declare_well_defined {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (f : M ≃ₗ[R] M) :
  LinearEquiv.det f if [Module.Free R M, Module.Finite R M]

--| def LinearEquiv.ofIsUnitDet.{u_1, u_2, u_3, u_4} {R : Type u_1} [CommRing R]
--|    {M : Type u_2} [AddCommGroup M] [Module R M] {M' : Type u_3} [AddCommGroup M']
--|    [Module R M'] {ι : Type u_4} [DecidableEq ι] [Fintype ι] {f : M →ₗ[R] M'}
--|    {v : Module.Basis ι R M} {v' : Module.Basis ι R M'}
--|    (h : IsUnit ((LinearMap.toMatrix v v') f).det) : M ≃ₗ[R] M'
--|   Builds a linear equivalence from a linear map whose determinant in some bases is a unit.
-- total

--| def LinearMap.equivOfIsUnitDet.{u_1, u_2} {R : Type u_1} [CommRing R] {M : Type u_2}
--|    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {f : M →ₗ[R] M}
--|    (h : IsUnit (LinearMap.det f)) : M ≃ₗ[R] M
--|   Builds a linear equivalence from an endomorphism whose determinant is a unit.
-- `[Module.Free R M] [Module.Finite R M]` and the proof argument guard it.
-- total

--| abbrev LinearMap.equivOfDetNeZero.{u_5, u_6} {𝕜 : Type u_5} [Field 𝕜] {M : Type u_6}
--|    [AddCommGroup M] [Module 𝕜 M] [FiniteDimensional 𝕜 M] (f : M →ₗ[𝕜] M)
--|    (hf : LinearMap.det f ≠ 0) : M ≃ₗ[𝕜] M
--|   Builds a linear equivalence from a linear map on a finite-dimensional vector space whose
--|   determinant is nonzero.
-- `[FiniteDimensional 𝕜 M]` and the proof argument guard it.
-- total

--| def Module.Basis.det.{u_1, u_2, u_4} {R : Type u_1} [CommRing R] {M : Type u_2}
--|    [AddCommGroup M] [Module R M] {ι : Type u_4} [DecidableEq ι] [Fintype ι]
--|    (e : Module.Basis ι R M) : M [⋀^ι]→ₗ[R] R
--|   The determinant of a family of vectors with respect to some basis, as an alternating
--|   multilinear map.
-- total

/-! ## Tags of operations not declared in this module -/
