module

public import Mathlib.Algebra.MvPolynomial.Eval
import all Mathlib.Algebra.MvPolynomial.Eval
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.MvPolynomial.Eval`

Mirror of `Mathlib.Algebra.MvPolynomial.Eval` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.MvPolynomial.Eval`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MvPolynomial.eval₂.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1}
--|    [CommSemiring R] [CommSemiring S₁] (f : R →+* S₁) (g : σ → S₁)
--|    (p : MvPolynomial σ R) : S₁
--|   Evaluate a polynomial `p` given a valuation `g` of all the variables and a ring hom `f` from
--|   the scalar ring to the target
-- total

--| def MvPolynomial.eval₂Hom.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1}
--|    [CommSemiring R] [CommSemiring S₁] (f : R →+* S₁) (g : σ → S₁) :
--|    MvPolynomial σ R →+* S₁
--|   `MvPolynomial.eval₂` as a `RingHom`.
-- total

--| def MvPolynomial.eval.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (f : σ → R) :
--|    MvPolynomial σ R →+* R
--|   Evaluate a polynomial `p` given a valuation `f` of all the variables
-- total

--| def MvPolynomial.map.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1}
--|    [CommSemiring R] [CommSemiring S₁] (f : R →+* S₁) :
--|    MvPolynomial σ R →+* MvPolynomial σ S₁
--|   `map f p` maps a polynomial `p` across a ring hom `f`
-- total

--| def MvPolynomial.mapAlgHom.{u, v, w, u_1} {R : Type u} {S₁ : Type v} {S₂ : Type w}
--|    {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] [CommSemiring S₂] [Algebra R S₁]
--|    [Algebra R S₂] (f : S₁ →ₐ[R] S₂) : MvPolynomial σ S₁ →ₐ[R] MvPolynomial σ S₂
--|   If `f : S₁ →ₐ[R] S₂` is a morphism of `R`-algebras, then so is `MvPolynomial.map f`.
-- total

--| def MvPolynomial.aeval.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1}
--|    [CommSemiring R] [CommSemiring S₁] [Algebra R S₁] (f : σ → S₁) :
--|    MvPolynomial σ R →ₐ[R] S₁
--|   A map `σ → S₁` where `S₁` is an algebra over `R` generates an `R`-algebra homomorphism from
--|   multivariate polynomials over `σ` to `S₁`.
-- total

--| def MvPolynomial.eval₂AlgHom.{u, v, u_1} (R : Type u) {S₁ : Type v} {σ : Type u_1}
--|    [CommSemiring R] [CommSemiring S₁] [Algebra R S₁] (g : σ → S₁) :
--|    MvPolynomial σ R →ₐ[R] S₁
--|   `MvPolynomial.eval₂ (algebraMap R S) g` as an `R`-algebra homomorphism.
-- total

--| def MvPolynomial.aevalTower.{u, u_1, u_2, u_3} {R : Type u} {σ : Type u_1}
--|    [CommSemiring R] {S : Type u_2} {A : Type u_3} [CommSemiring S] [CommSemiring A]
--|    [Algebra S R] [Algebra S A] (f : R →ₐ[S] A) (X : σ → A) : MvPolynomial σ R →ₐ[S] A
--|   Version of `aeval` for defining algebra homs out of `MvPolynomial σ R` over a smaller base
--|   ring than `R`.
-- total

--| def MvPolynomial.algebraMvPolynomial.{u_2, u_3, u_4} {R : Type u_2} {S : Type u_3}
--|    {σ : Type u_4} [CommSemiring R] [CommSemiring S] [Algebra R S] :
--|    Algebra (MvPolynomial σ R) (MvPolynomial σ S)
--|   If `S` is an `R`-algebra, then `MvPolynomial σ S` is a `MvPolynomial σ R` algebra.
--|
--|   Warning: This produces a diamond for `Algebra (MvPolynomial σ R) (MvPolynomial σ (MvPolynomial
--|   σ S))`. That's why it is not a global instance.
-- total

/-! ## Tags of operations not declared in this module -/
