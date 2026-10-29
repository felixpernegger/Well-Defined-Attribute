module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import all Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Category.ModuleCat.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.RootSystem.Defs
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.RootSystem.IsValuedIn`

Mirror of `Mathlib.LinearAlgebra.RootSystem.IsValuedIn` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.RootSystem.IsValuedIn`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev RootPairing.IsCrystallographic.{u_1, u_2, u_4, u_5} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) : Prop
--|   A root pairing is said to be crystallographic if the pairing between a root and coroot is
--|   always an integer.
-- total

--| def RootPairing.pairingIn.{u_1, u_2, u_4, u_5, u_6} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_6) [CommRing S]
--|    [Algebra S R] [P.IsValuedIn S] (i j : ι) : S
--|   A variant of `RootPairing.pairing` for root pairings which are valued in a smaller set of
--|   coefficients.
--|
--|   Note that it is uniquely-defined only when the map `S → R` is injective, i.e., when we have
--|   `[FaithfulSMul S R]`.
-- Questionable: a chosen preimage of `P.pairing i j` in `S`; the docstring says
-- it is "uniquely-defined only when the map `S → R` is injective" (e.g. `S = ℤ` in characteristic
-- `p` gives an arbitrary integer lift).
declare_well_defined {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type*) [CommRing S]
    [Algebra S R] [P.IsValuedIn S] (i j : ι) :
  P.pairingIn S i j if Function.Injective (algebraMap S R)

--| abbrev RootPairing.rootSpan.{u_1, u_2, u_4, u_5, u_6} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_6) [CommRing S]
--|    [Module S M] : Submodule S M
--|   The `S`-span of roots.
-- total

--| abbrev RootPairing.corootSpan.{u_1, u_2, u_4, u_5, u_6} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_6) [CommRing S]
--|    [Module S N] : Submodule S N
--|   The `S`-span of coroots.
-- total

--| abbrev RootPairing.rootSpanMem.{u_1, u_2, u_4, u_5, u_6} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_6) [CommRing S]
--|    [Module S M] (i : ι) : ↥(P.rootSpan S)
--|   A root, seen as an element of the span of roots.
-- total

--| abbrev RootPairing.corootSpanMem.{u_1, u_2, u_4, u_5, u_6} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_6) [CommRing S]
--|    [Module S N] (i : ι) : ↥(P.corootSpan S)
--|   A coroot, seen as an element of the span of coroots.
-- total

--| def RootPairing.root'In.{u_1, u_2, u_4, u_5, u_6} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_6) [CommRing S]
--|    [Algebra S R] [Module S N] [IsScalarTower S R N] [FaithfulSMul S R] [P.IsValuedIn S]
--|    (i : ι) : Module.Dual S ↥(P.corootSpan S)
--|   The `S`-linear map on the span of coroots given by evaluating at a root.
-- total

--| def RootPairing.coroot'In.{u_1, u_2, u_4, u_5, u_6} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_6) [CommRing S]
--|    [Algebra S R] [Module S M] [IsScalarTower S R M] [FaithfulSMul S R] [P.IsValuedIn S]
--|    (i : ι) : Module.Dual S ↥(P.rootSpan S)
--|   The `S`-linear map on the span of roots given by evaluating at a coroot.
-- total

--| def RootPairing.coxeterWeightIn.{u_1, u_2, u_4, u_5, u_7} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_4} {N : Type u_5} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type u_7) [CommRing S]
--|    [Algebra S R] [P.IsValuedIn S] (i j : ι) : S
--|   A variant of `RootPairing.coxeterWeight` for root pairings which are valued in a smaller set
--|   of coefficients.
--|
--|   Note that it is uniquely-defined only when the map `S → R` is injective, i.e., when we have
--|   `[FaithfulSMul S R]`.
-- Questionable: product of two `pairingIn`, so an arbitrary choice when
-- `S → R` is not injective, as the docstring says (see `pairingIn`).
declare_well_defined {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type*) [CommRing S]
    [Algebra S R] [P.IsValuedIn S] (i j : ι) :
  P.coxeterWeightIn S i j if Function.Injective (algebraMap S R)

/-! ## Tags of operations not declared in this module -/
