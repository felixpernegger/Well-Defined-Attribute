module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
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
# Well-definedness tags for `Mathlib.RingTheory.Spectrum.Prime.FreeLocus`

The tags that can first be stated in `Mathlib.RingTheory.Spectrum.Prime.FreeLocus` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Module.rankAtStalk.{uR, uM} {R : Type uR} (M : Type uM) [CommRing R] [AddCommGroup M]
--|    [Module R M] (p : PrimeSpectrum R) : ℕ
--|   The rank of `M` at the stalk of `p` is the rank of `Mₚ` as a `Rₚ`-module.
-- Questionable: undocumented, inherits the `Module.finrank` convention `0` for
-- infinite rank of the stalk `Mₚ` (tagged as `finrank`).
declare_well_defined {R : Type*} (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (p : PrimeSpectrum R) :
  Module.rankAtStalk M p if
  Module.rank (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) <
    Cardinal.aleph0

/-! ## Tags of operations not declared in this module -/
