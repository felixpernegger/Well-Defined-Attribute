import Mathlib.RingTheory.KrullDimension.Module
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedOldMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
import WellDefinedOldMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products
import WellDefinedOldMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedOldMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedOldMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.PowerSeries.Basic
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.KrullDimension.Module`

Mirror of `Mathlib.RingTheory.KrullDimension.Module` (see `Archive/scripts/mirror.py`). The imports and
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
