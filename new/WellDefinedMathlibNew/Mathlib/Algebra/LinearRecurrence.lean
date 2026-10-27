import Mathlib.Algebra.LinearRecurrence
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.GCDMonoid.Finset
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlibNew.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.Algebra.LinearRecurrence`

Mirror of `Mathlib.Algebra.LinearRecurrence` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.LinearRecurrence`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def LinearRecurrence.IsSolution.{u_1} {R : Type u_1} [CommSemiring R]
--|    (E : LinearRecurrence R) (u : ℕ → R) : Prop
--|   We say that a sequence `u` is solution of `LinearRecurrence order coeffs` when we have `u (n +
--|   order) = ∑ i : Fin order, coeffs i * u (n + i)` for any `n`.
-- total

--| def LinearRecurrence.mkSol.{u_1} {R : Type u_1} [CommSemiring R] (E : LinearRecurrence R)
--|    (init : Fin E.order → R) : ℕ → R
--|   A solution of a `LinearRecurrence` which satisfies certain initial conditions. We will prove
--|   this is the only such solution.
-- total

--| def LinearRecurrence.solSpace.{u_1} {R : Type u_1} [CommSemiring R]
--|    (E : LinearRecurrence R) : Submodule R (ℕ → R)
--|   The space of solutions of `E`, as a `Submodule` over `R` of the module `ℕ → R`.
-- total

--| def LinearRecurrence.toInit.{u_1} {R : Type u_1} [CommSemiring R]
--|    (E : LinearRecurrence R) : ↥E.solSpace ≃ₗ[R] Fin E.order → R
--|   The function that maps a solution `u` of `E` to its first `E.order` terms as a `LinearEquiv`.
-- total

--| def LinearRecurrence.basis.{u_1} {R : Type u_1} [CommSemiring R]
--|    (E : LinearRecurrence R) : Module.Basis (Fin E.order) R ↥E.solSpace
--|   A basis of the solution space given by solutions whose initial conditions are the standard
--|   basis vectors
-- total

--| def LinearRecurrence.tupleSucc.{u_1} {R : Type u_1} [CommSemiring R]
--|    (E : LinearRecurrence R) : (Fin E.order → R) →ₗ[R] Fin E.order → R
--|   `E.tupleSucc` maps `![s₀, s₁, ..., sₙ]` to `![s₁, ..., sₙ, ∑ (E.coeffs i) * sᵢ]`, where `n :=
--|   E.order`.
-- total

--| def LinearRecurrence.charPoly.{u_1} {R : Type u_1} [CommRing R] (E : LinearRecurrence R) :
--|    Polynomial R
--|   The characteristic polynomial of `E` is `X ^ E.order - ∑ i : Fin E.order, (E.coeffs i) * X ^
--|   i`.
-- total

/-! ## Tags of operations not declared in this module -/
