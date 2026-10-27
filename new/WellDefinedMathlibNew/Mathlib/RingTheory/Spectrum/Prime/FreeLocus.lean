import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Category.ModuleCat.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Round
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlibNew.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlibNew.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Totient
import WellDefinedMathlibNew.Mathlib.GroupTheory.Exponent
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedMathlibNew.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Spectrum.Prime.FreeLocus`

Mirror of `Mathlib.RingTheory.Spectrum.Prime.FreeLocus` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.Spectrum.Prime.FreeLocus`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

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
