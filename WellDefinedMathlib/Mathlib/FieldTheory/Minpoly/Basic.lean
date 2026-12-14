module

public import Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.FieldTheory.Minpoly.Basic`

The tags that can first be stated in `Mathlib.FieldTheory.Minpoly.Basic` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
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
