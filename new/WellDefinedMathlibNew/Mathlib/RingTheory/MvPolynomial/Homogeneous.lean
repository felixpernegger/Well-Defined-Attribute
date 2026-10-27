import Mathlib.RingTheory.MvPolynomial.Homogeneous
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlibNew.Mathlib.Data.Matrix.Basis
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.RingTheory.MvPolynomial.Homogeneous`

Mirror of `Mathlib.RingTheory.MvPolynomial.Homogeneous` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.MvPolynomial.Homogeneous`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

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
