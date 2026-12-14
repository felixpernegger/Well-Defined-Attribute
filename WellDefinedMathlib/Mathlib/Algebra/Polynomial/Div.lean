module

public import Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Div`

The tags that can first be stated in `Mathlib.Algebra.Polynomial.Div` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Polynomial.divByMonic.{u} {R : Type u} [Ring R] (p q : Polynomial R) : Polynomial R
--|   `divByMonic`, denoted as `p /ₘ q`, gives the quotient of `p` by a monic polynomial `q`.
-- The docstring: quotient "by a monic polynomial `q`"; `0` otherwise
-- (`divByMonic_eq_of_not_monic`, undocumented).
declare_well_defined {R : Type*} [Ring R] (p q : Polynomial R) :
  Polynomial.divByMonic p q if q.Monic

--| def Polynomial.modByMonic.{u} {R : Type u} [Ring R] (p q : Polynomial R) : Polynomial R
--|   `modByMonic`, denoted as `p  %ₘ q`, gives the remainder of `p` by a monic polynomial `q`.
-- The docstring: remainder "by a monic polynomial `q`"; `p %ₘ q = p` otherwise (undocumented).
declare_well_defined {R : Type*} [Ring R] (p q : Polynomial R) :
  Polynomial.modByMonic p q if q.Monic

--| def Polynomial.rootMultiplicity.{u} {R : Type u} [Ring R] (a : R) (p : Polynomial R) : ℕ
--|   The largest power of `X - C a` which divides `p`.
-- `rootMultiplicity a 0 = 0` (`rootMultiplicity_zero`, undocumented), though every power of
-- `X - C a` divides `0`. `0` at non-roots is honest.
declare_well_defined {R : Type*} [Ring R] (a : R) (p : Polynomial R) :
  Polynomial.rootMultiplicity a p if p ≠ 0

/-! ## Tags of operations not declared in this module -/
