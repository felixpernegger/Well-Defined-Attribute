module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import all Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Eval.Defs`

Mirror of `Mathlib.Algebra.Polynomial.Eval.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Polynomial.Eval.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Polynomial.eval₂.{u_1, u_2} {R : Type u_1} {S : Type u_2} [Semiring R] [Semiring S]
--|    (f : R →+* S) (x : S) (p : Polynomial R) : S
--|   Evaluate a polynomial `p` given a ring hom `f` from the scalar ring to the target and a value
--|   `x` for the variable in the target
-- total

--| def Polynomial.eval₂AddMonoidHom.{u, v} {R : Type u} {S : Type v} [Semiring R]
--|    [Semiring S] (f : R →+* S) (x : S) : Polynomial R →+ S
--|   `eval₂AddMonoidHom (f : R →+* S) (x : S)` is the `AddMonoidHom` from `R[X]` to `S` obtained by
--|   evaluating the pushforward of `p` along `f` at `x`.
-- total

--| def Polynomial.eval₂RingHom'.{u, v} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
--|    (f : R →+* S) (x : S) (hf : ∀ (a : R), Commute (f a) x) : Polynomial R →+* S
--|   `eval₂` as a `RingHom` for noncommutative rings
-- total

--| def Polynomial.eval₂RingHom.{u, v} {R : Type u} {S : Type v} [Semiring R] [CommSemiring S]
--|    (f : R →+* S) (x : S) : Polynomial R →+* S
--|   `eval₂` as a `RingHom`
-- total

--| def Polynomial.eval.{u} {R : Type u} [Semiring R] (x : R) (p : Polynomial R) : R
--|   `eval x p` is the evaluation of the polynomial `p` at `x`
-- total

--| def Polynomial.IsRoot.{u} {R : Type u} [Semiring R] (p : Polynomial R) (a : R) : Prop
--|   `IsRoot p x` implies `x` is a root of `p`. The evaluation of `p` at `x` is zero
-- total

--| def Polynomial.comp.{u} {R : Type u} [Semiring R] (p q : Polynomial R) : Polynomial R
--|   The composition of polynomials as a polynomial.
-- total

--| def Polynomial.map.{u, v} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
--|    (f : R →+* S) : Polynomial R → Polynomial S
--|   `map f p` maps a polynomial `p` across a ring hom `f`
-- total

--| def Polynomial.mapRingHom.{u, v} {R : Type u} {S : Type v} [Semiring R] [Semiring S]
--|    (f : R →+* S) : Polynomial R →+* Polynomial S
--|   `Polynomial.map` as a `RingHom`.
-- total

--| def Polynomial.evalRingHom.{u} {R : Type u} [CommSemiring R] : R → Polynomial R →+* R
--|   `eval r`, regarded as a ring homomorphism from `R[X]` to `R`.
-- total

--| def Polynomial.compRingHom.{u} {R : Type u} [CommSemiring R] :
--|    Polynomial R → Polynomial R →+* Polynomial R
--|   `comp p`, regarded as a ring homomorphism from `R[X]` to itself.
-- total

/-! ## Tags of operations not declared in this module -/
