import Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Div
import WellDefinedMathlibNew.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlibNew.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlibNew.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Aleph
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Finite

/-!
# Well-definedness tags for `Mathlib.FieldTheory.Minpoly.Basic`

Mirror of `Mathlib.FieldTheory.Minpoly.Basic` (see `new/scripts/mirror.py`). The imports and the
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
