module

public import Mathlib.Algebra.Polynomial.Div
import all Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Div`

Mirror of `Mathlib.Algebra.Polynomial.Div` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Polynomial.Div`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Polynomial.divModByMonicAux.{u} {R : Type u} [Ring R] (_p : Polynomial R)
--|    {q : Polynomial R} : q.Monic → Polynomial R × Polynomial R
--|   See `divByMonic`.
-- skip: implementation detail of `divByMonic` and `modByMonic`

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
