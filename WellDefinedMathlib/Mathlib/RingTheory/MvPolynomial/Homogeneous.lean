module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import all Mathlib.RingTheory.MvPolynomial.Homogeneous
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.RingTheory.MvPolynomial.Homogeneous`

Mirror of `Mathlib.RingTheory.MvPolynomial.Homogeneous` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.MvPolynomial.Homogeneous`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MvPolynomial.IsHomogeneous.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R]
--|    (φ : MvPolynomial σ R) (n : ℕ) : Prop
--|   A multivariate polynomial `φ` is homogeneous of degree `n` if all monomials occurring in `φ`
--|   have degree `n`.
-- total

--| def MvPolynomial.homogeneousSubmodule.{u_1, u_3} (σ : Type u_1) (R : Type u_3)
--|    [CommSemiring R] (n : ℕ) : Submodule R (MvPolynomial σ R)
--|   The submodule of homogeneous `MvPolynomial`s of degree `n`.
-- total

--| def MvPolynomial.homogeneousComponent.{u_1, u_3} {σ : Type u_1} {R : Type u_3}
--|    [CommSemiring R] (n : ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R
--|   `homogeneousComponent n φ` is the part of `φ` that is homogeneous of degree `n`. See
--|   `sum_homogeneousComponent` for the statement that `φ` is equal to the sum of all its
--|   homogeneous components.
-- total

--| abbrev MvPolynomial.decomposition.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] :
--|    DirectSum.Decomposition (MvPolynomial.homogeneousSubmodule σ R)
--|   The decomposition of `MvPolynomial σ R` into homogeneous submodules.
-- total

--| abbrev MvPolynomial.gradedAlgebra.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] :
--|    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R)
--|   `MvPolynomial σ R` as a graded algebra, graded by the degree. We do not make this a global
--|   instance because one may want to consider a different graded algebra structure on
--|   `MvPolynomial σ R`, induced by another weight function. To make it a local instance, you may
--|   use `attribute [local instance] MvPolynomial.gradedAlgebra`.
-- total

/-! ## Tags of operations not declared in this module -/
