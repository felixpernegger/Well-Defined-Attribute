module

public import Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Determinant`

The tags that can first be stated in `Mathlib.LinearAlgebra.Determinant` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
