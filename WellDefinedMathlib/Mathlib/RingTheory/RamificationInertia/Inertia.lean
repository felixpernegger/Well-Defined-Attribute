module

public import Mathlib.RingTheory.RamificationInertia.Inertia
import all Mathlib.RingTheory.RamificationInertia.Inertia
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.RamificationInertia.Inertia`

Mirror of `Mathlib.RingTheory.RamificationInertia.Inertia` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.RamificationInertia.Inertia`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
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
