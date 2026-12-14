module

public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.Data.Finset.Density
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-definedness tags for `Mathlib.NumberTheory.RamificationInertia.Ramification`

The tags that can first be stated in `Mathlib.NumberTheory.RamificationInertia.Ramification` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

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
