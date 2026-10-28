import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import WellDefinedMathlibNew.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.Gauge
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Affine.Isometry
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Operator.Mul
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlibNew.Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import WellDefinedMathlibNew.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Determinant
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Polynomial.Bernstein
import WellDefinedMathlibNew.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic`

Mirror of `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic` (see
`new/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined trusted {A : Type*} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A]
    [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [StarOrderedRing A]
    [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
    (a : A) (y : NNReal) :
  CFC.nnrpow a y if [0 ≤ a, y ≠ 0]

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
declare_well_defined trusted {A : Type*} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A]
    [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [StarOrderedRing A]
    [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
    (a : A) :
  CFC.sqrt a if 0 ≤ a

--| def CFC.rpow.{u_1} {A : Type u_1} [PartialOrder A] [Ring A] [StarRing A]
--|    [TopologicalSpace A] [StarOrderedRing A] [Algebra ℝ A]
--|    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A] (a : A)
--|    (y : ℝ) : A
--|   Real powers of operators, based on the unital continuous functional calculus.
-- Questionable: `cfc` of `x ↦ x ^ y` on `ℝ≥0`: the `cfc` junk `0` unless `0 ≤ a`; for `y < 0`
-- the function is discontinuous at `0` (`0 ^ y = 0`), so `a` must be invertible (if `0` is an
-- isolated point of the spectrum the value is a pseudo-inverse power, not `a ^ y`).
declare_well_defined trusted {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
    [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [NonnegSpectrumClass ℝ A] (a : A) (y : ℝ) :
  CFC.rpow a y if [0 ≤ a, y < 0 → IsUnit a]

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
