import Mathlib.NumberTheory.RamificationInertia.Ramification
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlib.Mathlib.Algebra.Order.Round
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.RamificationInertia.Ramification`

Mirror of `Mathlib.NumberTheory.RamificationInertia.Ramification` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.RamificationInertia.Ramification`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Ideal.ramificationIdx'.{u, v} {R : Type u} [CommRing R] {S : Type v} [CommRing S]
--|    [Algebra R S] (p : Ideal R) (P : Ideal S) : ℕ
--|   The ramification index of `P` over `p` is the largest exponent `n` such that `p` is contained
--|   in `P^n`.
--|
--|   In particular, if `p` is not contained in `P^n`, then the ramification index is 0.
--|
--|   If there is no largest such `n` (e.g. because `p = ⊥`), then `ramificationIdx'` is defined to
--|   be 0.
--|   …
-- Questionable: the docstring documents `0` if there is no largest `n` with
-- `map f p ≤ P ^ n` (e.g. `p = ⊥`); `0` for `¬map f p ≤ P` is the honest largest exponent.
declare_well_defined {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    (p : Ideal R) (P : Ideal S) :
  Ideal.ramificationIdx' p P if BddAbove {n : ℕ | Ideal.map (algebraMap R S) p ≤ P ^ n} by
  · exact ⟨0, by simp⟩

/-! ## Tags of operations not declared in this module -/
