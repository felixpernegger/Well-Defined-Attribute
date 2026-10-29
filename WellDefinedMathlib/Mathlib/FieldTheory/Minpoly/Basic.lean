module

public import Mathlib.FieldTheory.Minpoly.Basic
import all Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite

/-!
# Well-definedness tags for `Mathlib.FieldTheory.Minpoly.Basic`

Mirror of `Mathlib.FieldTheory.Minpoly.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.FieldTheory.Minpoly.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
