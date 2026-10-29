module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import all Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Category.ModuleCat.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Totient
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Spectrum.Prime.FreeLocus`

Mirror of `Mathlib.RingTheory.Spectrum.Prime.FreeLocus` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.Spectrum.Prime.FreeLocus`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Module.freeLocus.{uR, uM} (R : Type uR) (M : Type uM) [CommRing R] [AddCommGroup M]
--|    [Module R M] : Set (PrimeSpectrum R)
--|   The free locus of a module, i.e. the set of primes `p` such that `Mₚ` is free over `Rₚ`.
-- total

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
