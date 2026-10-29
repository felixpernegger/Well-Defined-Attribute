module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Complex.Trigonometric
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

Mirror of `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.pi : ℝ
--|   The number π = 3.14159265... Defined here using choice as twice a zero of cos in [1,2], from
--|   which one can derive all its properties. For explicit bounds on π, see
--|   `Mathlib/Analysis/Real/Pi/Bounds.lean`.
--|
--|   Denoted `π`, once the `Real` namespace is opened.
-- total

--| def NNReal.pi : NNReal
--|   `π` considered as a nonnegative real.
-- total

--| def Real.sqrtTwoAddSeries (x : ℝ) : ℕ → ℝ
--|   the series `sqrtTwoAddSeries x n` is `sqrt(2 + sqrt(2 + ... ))` with `n` square roots,
--|   starting with `x`. We define it here because `cos (pi / 2 ^ (n+1)) = sqrtTwoAddSeries 0 n / 2`
-- total

--| def Real.sinOrderIso : ↑(Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ≃o ↑(Set.Icc (-1) 1)
--|   `Real.sin` as an `OrderIso` between `[-(π / 2), π / 2]` and `[-1, 1]`.
-- total

/-! ## Tags of operations not declared in this module -/
