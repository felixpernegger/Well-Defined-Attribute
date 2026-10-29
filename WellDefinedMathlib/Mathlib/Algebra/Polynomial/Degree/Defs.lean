module

public import Mathlib.Algebra.Polynomial.Degree.Defs
import all Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Degree.Defs`

Mirror of `Mathlib.Algebra.Polynomial.Degree.Defs` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Polynomial.Degree.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Polynomial.degree.{u} {R : Type u} [Semiring R] (p : Polynomial R) : WithBot ℕ
--|   `degree p` is the degree of the polynomial `p`, i.e. the largest `X`-exponent in `p`. `degree
--|   p = some n` when `p ≠ 0` and `n` is the highest power of `X` that appears in `p`, otherwise
--|   `degree 0 = ⊥`.
-- `degree 0 = ⊥` is documented and is the usual `-∞`.
-- total

--| def Polynomial.natDegree.{u} {R : Type u} [Semiring R] (p : Polynomial R) : ℕ
--|   `natDegree p` forces `degree p` to ℕ, by defining `natDegree 0 = 0`.
-- Questionable: `natDegree 0 = 0` is documented, but the zero polynomial has degree `⊥`.
declare_well_defined {R : Type*} [Semiring R] (p : Polynomial R) : p.natDegree if p ≠ 0

--| def Polynomial.leadingCoeff.{u} {R : Type u} [Semiring R] (p : Polynomial R) : R
--|   `leadingCoeff p` gives the coefficient of the highest power of `X` in `p`.
-- The zero polynomial has no highest power of `X`.
declare_well_defined {R : Type*} [Semiring R] (p : Polynomial R) : p.leadingCoeff if p ≠ 0

--| def Polynomial.Monic.{u} {R : Type u} [Semiring R] (p : Polynomial R) : Prop
--|   a polynomial is `Monic` if its leading coefficient is 1
-- total

--| def Polynomial.nextCoeff.{u} {R : Type u} [Semiring R] (p : Polynomial R) : R
--|   The second-highest coefficient, or 0 for constants
-- `0` for constants is documented: the coefficient of `X⁻¹`, consistent with Vieta.
-- total

/-! ## Tags of operations not declared in this module -/
