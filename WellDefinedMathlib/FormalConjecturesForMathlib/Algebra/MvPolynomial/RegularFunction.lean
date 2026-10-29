module

public import FormalConjecturesForMathlib.Algebra.MvPolynomial.RegularFunction
import all FormalConjecturesForMathlib.Algebra.MvPolynomial.RegularFunction
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Matrix.Mul

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Algebra.MvPolynomial.RegularFunction`

Mirror of `FormalConjecturesForMathlib.Algebra.MvPolynomial.RegularFunction` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Algebra.MvPolynomial.RegularFunction`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev MvPolynomial.RegularFunction.{u_1, u_2, u_3} (k : Type u_1) [CommRing k]
--|    (σ : Type u_2) (τ : Type u_3) : Type (max (max u_3 u_1) u_2)
--|   The type of regular functions from $k^σ$ to $k^τ$.
-- total

--| def MvPolynomial.RegularFunction.Jacobian.{u_1, u_2, u_3} {k : Type u_1} [CommRing k]
--|    {σ : Type u_2} {τ : Type u_3} (F : MvPolynomial.RegularFunction k σ τ) :
--|    Matrix σ τ (MvPolynomial σ k)
--|   The Jacobian of a vector valued polynomial function, viewed as a polynomial.
-- total

--| def MvPolynomial.RegularFunction.comp.{u_1, u_2, u_3, u_4} {k : Type u_1} [CommRing k]
--|    {σ : Type u_2} {τ : Type u_3} {ι : Type u_4}
--|    (F : MvPolynomial.RegularFunction k σ τ) (G : MvPolynomial.RegularFunction k τ ι) :
--|    MvPolynomial.RegularFunction k σ ι
--|   The composition of two vector valued polynomial functions.
-- total

--| def MvPolynomial.RegularFunction.id.{u_1, u_2} (k : Type u_1) [CommRing k]
--|    (σ : Type u_2) : MvPolynomial.RegularFunction k σ σ
-- total

--| def MvPolynomial.RegularFunction.aeval.{u_1, u_5, u_6, u_7} {k : Type u_1} [CommRing k]
--|    {σ : Type u_5} {τ : Type u_6} {S₁ : Type u_7} [CommSemiring S₁] [Algebra k S₁]
--|    (F : MvPolynomial.RegularFunction k σ τ) : (σ → S₁) → τ → S₁
--|   The evaluation of a regular function `f` over `k` at some point `a` with coordinates in some
--|   algebra over `k`
-- total

/-! ## Tags of operations not declared in this module -/
