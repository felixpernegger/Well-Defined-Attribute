import Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Div
import WellDefinedOldMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedOldMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedOldMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Aleph
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Finite

/-!
# Well-definedness tags for `Mathlib.FieldTheory.Minpoly.Basic`

Mirror of `Mathlib.FieldTheory.Minpoly.Basic` (see `Archive/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.FieldTheory.Minpoly.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def minpoly.{u_1, u_2} (A : Type u_1) {B : Type u_2} [CommRing A] [Ring B] [Algebra A B]
--|    (x : B) : Polynomial A
--|   Suppose `x : B`, where `B` is an `A`-algebra.
--|
--|   The minimal polynomial `minpoly A x` of `x` is a monic polynomial with coefficients in `A` of
--|   smallest degree that has `x` as its root, if such exists (`IsIntegral A x`) or zero otherwise.
--|
--|   For example, if `V` is a `𝕜`-vector space for some field `𝕜` and `f : V →ₗ[𝕜] V` then the
--|   minimal polynomial of `f` is `minpoly 𝕜 f`.
-- Questionable: the docstring documents `0` if `x` is not integral (`minpoly.eq_zero`);
-- there is no monic annihilating polynomial then.
declare_well_defined (A : Type*) {B : Type*} [CommRing A] [Ring B] [Algebra A B] (x : B) :
  minpoly A x if IsIntegral A x

/-! ## Tags of operations not declared in this module -/
