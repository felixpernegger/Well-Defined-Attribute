import Mathlib.RingTheory.RamificationInertia.Inertia
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedOldMathlib.Mathlib.Algebra.Order.Round
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedOldMathlib.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import WellDefinedOldMathlib.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Determinant
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedOldMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.RamificationInertia.Inertia`

Mirror of `Mathlib.RingTheory.RamificationInertia.Inertia` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.RamificationInertia.Inertia`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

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
-- Only the documented junk is excluded; the inherited `finrank` junk (infinite residue field
-- extension) is not, since the needed `Algebra` instance is only a local `letI`.
declare_well_defined {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R] [Algebra R S] :
    q.inertiaDeg R if q.IsPrime

/-! ## Tags of operations not declared in this module -/
