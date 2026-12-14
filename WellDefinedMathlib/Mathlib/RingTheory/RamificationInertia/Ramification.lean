module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.NumberTheory.RamificationInertia.Ramification
public import WellDefinedMathlib.Mathlib.RingTheory.AlgebraicIndependent.Basic
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.RamificationInertia.Ramification`

The tags that can first be stated in `Mathlib.RingTheory.RamificationInertia.Ramification` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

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
-- Questionable: only the documented junk is excluded; the `ENat.toNat` junk for infinite length
-- is not (the length is of a localization built inside the definition).
-- trusted: false obligation, `length ≠ ⊤` (the `ENat.toNat` junk) is not implied by `q.IsPrime`
declare_well_defined trusted {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R]
    [Algebra R S] :
    q.ramificationIdx R if q.IsPrime

/-! ## Tags of operations not declared in this module -/
