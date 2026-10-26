import Mathlib.RingTheory.KrullDimension.Module
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlibNew.Mathlib.CategoryTheory.ConcreteCategory.Forget
import WellDefinedMathlibNew.Mathlib.CategoryTheory.Limits.Shapes.Products
import WellDefinedMathlibNew.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlibNew.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.PowerSeries.Basic
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.KrullDimension.Module`

Mirror of `Mathlib.RingTheory.KrullDimension.Module` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.KrullDimension.Module`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Module.supportDim.{u_1, u_2} (R : Type u_1) [CommRing R] (M : Type u_2)
--|    [AddCommGroup M] [Module R M] : WithBot ℕ∞
--|   The krull dimension of module, defined as `krullDim` of its support.
-- `⊥` for the zero module (empty support), as `ringKrullDim`: honest.
-- total

/-! ## Tags of operations not declared in this module -/
