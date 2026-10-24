import Mathlib.RingTheory.RamificationInertia.Ramification
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.CategoryTheory.Functor.Basic
import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.RamificationInertia.Ramification`

Mirror of `Mathlib.RingTheory.RamificationInertia.Ramification` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.RamificationInertia.Ramification`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Ideal.ramificationIdx.{u_1, u_2} {S : Type u_1} [CommRing S] (q : Ideal S)
--|    (R : Type u_2) [CommRing R] [Algebra R S] : ℕ
--|   Let `S/R` be an extension of rings, and let `q` be a prime ideal of `S` lying over a prime
--|   ideal `p` of `R`. Let `Sq` be the localization of `S` and `q`, and let `pSq` be the image of
--|   `p` in `Sq`. Then the ramification index of `q` over `R` is defined to be the length of the
--|   quotient `Sq/pSq` as an `Sq`-module.
--|
--|   When `q` is not prime, we use a junk value of `0`.
--|
--|   This will eventually replace the existing definition of `Ideal.ramificationIdx'`.
-- Only the documented junk is excluded; the `ENat.toNat` junk for infinite length is not.
declare_well_defined {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R] [Algebra R S] :
    q.ramificationIdx R if q.IsPrime

/-! ## Tags of operations not declared in this module -/
