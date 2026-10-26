import Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Basic
import WellDefinedMathlibNew.Mathlib.Data.Matrix.Basis
import WellDefinedMathlibNew.Mathlib.Data.Set.Card
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlibNew.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Jacobson.Radical
import WellDefinedMathlibNew.Mathlib.RingTheory.Multiplicity
import WellDefinedMathlibNew.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.RingTheory.KrullDimension.Basic`

Mirror of `Mathlib.RingTheory.KrullDimension.Basic` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.KrullDimension.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
