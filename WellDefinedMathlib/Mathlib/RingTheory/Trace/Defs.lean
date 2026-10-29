module

public import Mathlib.RingTheory.Trace.Defs
import all Mathlib.RingTheory.Trace.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Nat.Totient
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Trace

/-!
# Well-definedness tags for `Mathlib.RingTheory.Trace.Defs`

Mirror of `Mathlib.RingTheory.Trace.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.RingTheory.Trace.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Algebra.trace.{u_1, u_2} (R : Type u_1) (S : Type u_2) [CommRing R] [CommRing S]
--|    [Algebra R S] : S →ₗ[R] R
--|   The trace of an element `s` of an `R`-algebra is the trace of `(s * ·)`, as an `R`-linear map.
-- `LinearMap.trace` is `0` without a finite basis (`trace_eq_zero_of_not_exists_basis`); the
-- implementation notes say finiteness is assumed in the lemmas. (`trace = 0` for inseparable
-- field extensions is a theorem, not junk.)
declare_well_defined (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (x : S) :
  Algebra.trace R S x if [Module.Free R S, Module.Finite R S]

--| def Algebra.traceForm.{u_1, u_2} (R : Type u_1) (S : Type u_2) [CommRing R] [CommRing S]
--|    [Algebra R S] : LinearMap.BilinForm R S
--|   The `traceForm` maps `x y : S` to the trace of `x * y`. It is a symmetric bilinear form and is
--|   nondegenerate if the extension is separable.
-- `trace R S (x * y)`, junk as `Algebra.trace`.
declare_well_defined (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (x y : S) :
  Algebra.traceForm R S x y if [Module.Free R S, Module.Finite R S]

/-! ## Tags of operations not declared in this module -/
