module

public import Mathlib.Dynamics.Newton
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.Dynamics.Newton`

The tags that can first be stated in `Mathlib.Dynamics.Newton` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Polynomial.newtonMap.{u_1, u_2} {R : Type u_1} {S : Type u_2} [CommRing R]
--|    [CommRing S] [Algebra R S] (P : Polynomial R) (x : S) : S
--|   Given a single-variable polynomial `P` with derivative `P'`, this is the map: `x ↦ x - P(x) /
--|   P'(x)`. When `P'(x)` is not a unit we use a junk-value pattern and send `x ↦ x`.
declare_well_defined {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (P : Polynomial R)
    (x : S) :
    P.newtonMap x if IsUnit (Polynomial.aeval x (Polynomial.derivative P))

/-! ## Tags of operations not declared in this module -/
