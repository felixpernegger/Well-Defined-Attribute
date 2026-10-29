module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import all Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Affine.Isometry
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Polynomial.Bernstein
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic`

Mirror of `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev NNReal.nnrpow (a b : NNReal) : NNReal
--|   Taking a nonnegative power of a nonnegative number. This is defined as a standalone definition
--|   in order to speed up automation such as `cfc_cont_tac`.
-- `a ^ (b : ℝ)` with `b ≥ 0`, `0 ^ 0 = 1`: no junk.
-- total

--| def CFC.nnrpow.{u_1} {A : Type u_1} [PartialOrder A] [NonUnitalRing A]
--|    [TopologicalSpace A] [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A]
--|    [IsScalarTower ℝ A A] [StarOrderedRing A]
--|    [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
--|    (a : A) (y : NNReal) : A
--|   Real powers of operators, based on the non-unital continuous functional calculus.
-- Questionable: `cfcₙ` junk `0` unless `0 ≤ a`; the module documents
-- `nnrpow a 0 = 0` (`cfcₙ` of a function with `f 0 = 1 ≠ 0`), where `a ^ 0` should be `1`.
declare_well_defined {A : Type*} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A]
    [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [StarOrderedRing A]
    [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
    (a : A) (y : NNReal) :
  CFC.nnrpow a y if [0 ≤ a, y ≠ 0] by
  · exact (NNReal.continuous_rpow_const y.2).continuousOn
  · simp [NNReal.nnrpow, h_wd_2]

--| instance CFC.instPowNNReal.{u_1} {A : Type u_1} [PartialOrder A] [NonUnitalRing A]
--|    [TopologicalSpace A] [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A]
--|    [IsScalarTower ℝ A A] [StarOrderedRing A]
--|    [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
--|    [NonnegSpectrumClass ℝ A] : Pow A NNReal

--| def CFC.sqrt.{u_1} {A : Type u_1} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A]
--|    [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
--|    [StarOrderedRing A] [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
--|    [NonnegSpectrumClass ℝ A] (a : A) : A
--|   Square roots of operators, based on the non-unital continuous functional calculus.
-- `cfcₙ NNReal.sqrt a`: junk `0` unless `0 ≤ a` (`sqrt_of_not_nonneg`), as `Real.sqrt`.
declare_well_defined {A : Type*} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A]
    [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [StarOrderedRing A]
    [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
    (a : A) :
  CFC.sqrt a if 0 ≤ a by
  · exact NNReal.continuous_sqrt.continuousOn
  · exact NNReal.sqrt_zero

--| def CFC.rpow.{u_1} {A : Type u_1} [PartialOrder A] [Ring A] [StarRing A]
--|    [TopologicalSpace A] [StarOrderedRing A] [Algebra ℝ A]
--|    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A] (a : A)
--|    (y : ℝ) : A
--|   Real powers of operators, based on the unital continuous functional calculus.
-- Questionable: `cfc` of `x ↦ x ^ y` on `ℝ≥0`: the `cfc` junk `0` unless `0 ≤ a`; for `y < 0`
-- the function is discontinuous at `0` (`0 ^ y = 0`), so `a` must be invertible (if `0` is an
-- isolated point of the spectrum the value is a pseudo-inverse power, not `a ^ y`).
declare_well_defined {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
    [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [NonnegSpectrumClass ℝ A] (a : A) (y : ℝ) :
  CFC.rpow a y if [0 ≤ a, y < 0 → IsUnit a] by
  · rcases le_or_gt 0 y with hy | hy
    · exact (NNReal.continuous_rpow_const hy).continuousOn
    · have hu := h_wd_2 hy
      intro x hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact ((spectrum.zero_mem_iff NNReal).1 hx) hu
      exact (NNReal.continuousAt_rpow_const (Or.inl hx0)).continuousWithinAt

--| instance CFC.instPowReal.{u_1} {A : Type u_1} [PartialOrder A] [Ring A] [StarRing A]
--|    [TopologicalSpace A] [StarOrderedRing A] [Algebra ℝ A]
--|    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A] : Pow A ℝ

--| def Units.cfcRpow.{u_1} {A : Type u_1} [PartialOrder A] [Ring A] [StarRing A]
--|    [TopologicalSpace A] [StarOrderedRing A] [Algebra ℝ A]
--|    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A] (a : Aˣ)
--|    (x : ℝ) (ha : 0 ≤ ↑a := by cfc_tac) : Aˣ
--|   `a ^ x` bundled as an element of `Aˣ` for `a : Aˣ`.
-- The proof argument `0 ≤ a` guards the domain.
-- total

/-! ## Tags of operations not declared in this module -/
