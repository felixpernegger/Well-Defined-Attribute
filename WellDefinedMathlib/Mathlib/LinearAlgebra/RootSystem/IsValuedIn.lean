module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Finset.Density
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.RootSystem.IsValuedIn`

The tags that can first be stated in `Mathlib.LinearAlgebra.RootSystem.IsValuedIn` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
