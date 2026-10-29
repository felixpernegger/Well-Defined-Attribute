module

public import Mathlib.Dynamics.Newton
import all Mathlib.Dynamics.Newton
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.Dynamics.Newton`

Mirror of `Mathlib.Dynamics.Newton` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Dynamics.Newton`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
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
