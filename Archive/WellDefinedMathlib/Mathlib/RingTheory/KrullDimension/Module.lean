import Mathlib.RingTheory.KrullDimension.Module
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Basic
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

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
