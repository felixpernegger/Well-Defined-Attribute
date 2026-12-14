module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Density
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.RamificationInertia.Inertia`

The tags that can first be stated in `Mathlib.RingTheory.RamificationInertia.Inertia` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Ideal.inertiaDeg.{u_1, u_2} {S : Type u_1} [CommRing S] (q : Ideal S) (R : Type u_2)
--|    [CommRing R] [Algebra R S] : ℕ
--|   Given a prime ideal `q` of an `R`-algebra `S`, the inertia degree of `q` over `R` is defined
--|   to be the degree of the residue field of `q` over the residue field of its preimage `p` in
--|   `R`.
--|
--|   When `q` is not prime, we use a junk value of `0`.
--|
--|   This will eventually replace the existing definition of `Ideal.inertiaDeg'`.
-- Questionable: only the documented junk is excluded; the inherited `finrank` junk (infinite
-- residue field extension) is not, since the needed `Algebra` instance is only a local `letI`.
-- trusted: false obligation, `Module.rank … < ℵ₀` (finite residue extension) is not implied by
-- `q.IsPrime`
declare_well_defined trusted {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R]
    [Algebra R S] :
    q.inertiaDeg R if q.IsPrime

/-! ## Tags of operations not declared in this module -/
