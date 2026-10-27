import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Complex.Log
import WellDefinedMathlibNew.Mathlib.CategoryTheory.ConcreteCategory.Forget
import WellDefinedMathlibNew.Mathlib.CategoryTheory.Limits.Shapes.Products
import WellDefinedMathlibNew.Mathlib.FieldTheory.Galois.Basic
import WellDefinedMathlibNew.Mathlib.NumberTheory.ArithmeticFunction.Moebius
import WellDefinedMathlibNew.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`

Mirror of `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Polynomial.cyclotomic'.{u_2} (n : ℕ) (R : Type u_2) [CommRing R] [IsDomain R] :
--|    Polynomial R
--|   The modified `n`-th cyclotomic polynomial with coefficients in `R`, it is the usual cyclotomic
--|   polynomial if there is a primitive `n`-th root of unity in `R`.
-- The product over the primitive roots in `R`, as documented ("modified"); `1` for
-- `n = 0` is the empty product.
-- total

--| def Polynomial.cyclotomic.{u_1} (n : ℕ) (R : Type u_1) [Ring R] : Polynomial R
--|   The `n`-th cyclotomic polynomial with coefficients in `R`.
-- Questionable: `cyclotomic 0 R = 1` is a separate case of the definition, undocumented;
-- `∏ d ∈ n.divisors, cyclotomic d R = X ^ n - 1` fails for `n = 0`.
declare_well_defined (n : ℕ) (R : Type*) [Ring R] : Polynomial.cyclotomic n R if n ≠ 0

/-! ## Tags of operations not declared in this module -/
