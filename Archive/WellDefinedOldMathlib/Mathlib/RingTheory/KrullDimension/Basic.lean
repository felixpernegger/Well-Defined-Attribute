import Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Basic
import WellDefinedOldMathlib.Mathlib.Data.Matrix.Basis
import WellDefinedOldMathlib.Mathlib.Data.Set.Card
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedOldMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.Jacobson.Radical
import WellDefinedOldMathlib.Mathlib.RingTheory.Multiplicity
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.RingTheory.KrullDimension.Basic`

Mirror of `Mathlib.RingTheory.KrullDimension.Basic` (see `Archive/scripts/mirror.py`). The imports and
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
