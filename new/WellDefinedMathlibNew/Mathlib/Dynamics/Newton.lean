import Mathlib.Dynamics.Newton
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Div
import WellDefinedMathlibNew.Mathlib.Data.Matrix.Basis
import WellDefinedMathlibNew.Mathlib.Data.Set.Card
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlibNew.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.Dynamics.Newton`

Mirror of `Mathlib.Dynamics.Newton` (see `old/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Dynamics.Newton`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Polynomial.newtonMap.{u_1, u_2} {R : Type u_1} {S : Type u_2} [CommRing R]
--|    [CommRing S] [Algebra R S] (P : Polynomial R) (x : S) : S
--|   Given a single-variable polynomial `P` with derivative `P'`, this is the map: `x ↦ x - P(x) /
--|   P'(x)`. When `P'(x)` is not a unit we use a junk-value pattern and send `x ↦ x`.
declare_well_defined {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (P : Polynomial R)
    (x : S) :
    P.newtonMap x if IsUnit (Polynomial.aeval x (Polynomial.derivative P))

/-! ## Tags of operations not declared in this module -/
