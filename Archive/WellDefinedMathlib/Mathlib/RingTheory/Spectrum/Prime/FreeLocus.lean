import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Category.ModuleCat.Basic
import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlib.Mathlib.Algebra.Order.Round
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Spectrum.Prime.FreeLocus`

Mirror of `Mathlib.RingTheory.Spectrum.Prime.FreeLocus` (see `Archive/scripts/mirror.py`). The imports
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
