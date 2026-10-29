module

public import Mathlib.RingTheory.KrullDimension.Module
import all Mathlib.RingTheory.KrullDimension.Module
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
public import WellDefinedMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
public import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.RingTheory.KrullDimension.Module`

Mirror of `Mathlib.RingTheory.KrullDimension.Module` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.KrullDimension.Module`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Module.supportDim.{u_1, u_2} (R : Type u_1) [CommRing R] (M : Type u_2)
--|    [AddCommGroup M] [Module R M] : WithBot ℕ∞
--|   The krull dimension of module, defined as `krullDim` of its support.
-- `⊥` for the zero module (empty support), as `ringKrullDim`: honest.
-- total

/-! ## Tags of operations not declared in this module -/
