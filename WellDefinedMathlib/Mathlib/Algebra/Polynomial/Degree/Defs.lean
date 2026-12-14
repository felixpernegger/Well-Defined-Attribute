module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Degree.Defs`

The tags that can first be stated in `Mathlib.Algebra.Polynomial.Degree.Defs` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Polynomial.natDegree.{u} {R : Type u} [Semiring R] (p : Polynomial R) : ℕ
--|   `natDegree p` forces `degree p` to ℕ, by defining `natDegree 0 = 0`.
-- Questionable: `natDegree 0 = 0` is documented, but the zero polynomial has degree `⊥`.
declare_well_defined {R : Type*} [Semiring R] (p : Polynomial R) : p.natDegree if p ≠ 0

--| def Polynomial.leadingCoeff.{u} {R : Type u} [Semiring R] (p : Polynomial R) : R
--|   `leadingCoeff p` gives the coefficient of the highest power of `X` in `p`.
-- The zero polynomial has no highest power of `X`.
declare_well_defined {R : Type*} [Semiring R] (p : Polynomial R) : p.leadingCoeff if p ≠ 0

/-! ## Tags of operations not declared in this module -/
