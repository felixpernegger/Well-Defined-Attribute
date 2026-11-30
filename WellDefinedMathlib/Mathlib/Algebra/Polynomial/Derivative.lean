module

public import Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Derivative`

Mirror of `Mathlib.Algebra.Polynomial.Derivative` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Polynomial.Derivative`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Polynomial.derivative.{u} {R : Type u} [Semiring R] : Polynomial R →ₗ[R] Polynomial R
--|   `derivative p` is the formal derivative of the polynomial `p`
-- total

--| def Polynomial.derivativeFinsupp.{u} {R : Type u} [Semiring R] :
--|    Polynomial R →ₗ[R] ℕ →₀ Polynomial R
--|   Iterated derivatives as a finite support function.
-- total

/-! ## Tags of operations not declared in this module -/
