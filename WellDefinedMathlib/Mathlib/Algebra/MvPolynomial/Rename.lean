module

public import Mathlib.Algebra.MvPolynomial.Rename
import all Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval

/-!
# Well-definedness tags for `Mathlib.Algebra.MvPolynomial.Rename`

Mirror of `Mathlib.Algebra.MvPolynomial.Rename` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.MvPolynomial.Rename`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MvPolynomial.rename.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4}
--|    [CommSemiring R] (f : σ → τ) : MvPolynomial σ R →ₐ[R] MvPolynomial τ R
--|   Rename all the variables in a multivariable polynomial.
-- total

--| def MvPolynomial.killCompl.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4}
--|    [CommSemiring R] {f : σ → τ} (hf : Function.Injective f) :
--|    MvPolynomial τ R →ₐ[R] MvPolynomial σ R
--|   Given a function between sets of variables `f : σ → τ` that is injective with proof `hf`,
--|   `MvPolynomial.killCompl hf` is the `AlgHom` from `R[τ]` to `R[σ]` that is left inverse to
--|   `rename f : R[σ] → R[τ]` and sends the variables in the complement of the range of `f` to `0`.
-- Sends variables outside the range of `f` to `0`, as documented.
-- total

--| def MvPolynomial.renameEquiv.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} (R : Type u_4)
--|    [CommSemiring R] (f : σ ≃ τ) : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R
--|   `MvPolynomial.rename e` is an equivalence when `e` is.
-- total

/-! ## Tags of operations not declared in this module -/
