module

public import Mathlib.RingTheory.KrullDimension.Basic
import all Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Jacobson.Radical
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.RingTheory.KrullDimension.Basic`

Mirror of `Mathlib.RingTheory.KrullDimension.Basic` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.KrullDimension.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ringKrullDim.{u_1} (R : Type u_1) [CommSemiring R] : WithBot ℕ∞
--|   The ring-theoretic Krull dimension is the Krull dimension of its spectrum ordered by
--|   inclusion.
-- `⊥` for the zero ring (no primes) and `⊤` for unbounded chains, as documented for
-- `Order.krullDim`: honest values.
-- total

--| abbrev Ring.KrullDimLE.{u_1} (n : ℕ) (R : Type u_1) [CommSemiring R] : Prop
--|   Type class for rings with krull dimension at most `n`.
-- total

--| abbrev FiniteRingKrullDim.{u_3} (R : Type u_3) [CommSemiring R] : Prop
--|   A ring has finite Krull dimension if its `PrimeSpectrum` is finite-dimensional (and non-
--|   empty).
-- total

/-! ## Tags of operations not declared in this module -/
