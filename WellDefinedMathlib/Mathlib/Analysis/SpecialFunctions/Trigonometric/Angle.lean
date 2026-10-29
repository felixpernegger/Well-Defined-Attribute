module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Totient
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle`

Mirror of `Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.Angle : Type
--|   The type of angles
-- total

--| instance Real.instNormedAddCommGroupAngle : NormedAddCommGroup Real.Angle

--| def Real.Angle.coe (r : ℝ) : Real.Angle
--|   The canonical map from `ℝ` to the quotient `Angle`.
-- total

--| instance Real.Angle.instCoe : Coe ℝ Real.Angle

--| instance Real.Angle.instCircularOrder : CircularOrder Real.Angle

--| def Real.Angle.coeHom : ℝ →+ Real.Angle
--|   Coercion `ℝ → Angle` as an additive homomorphism.
-- total

--| def Real.Angle.sin (θ : Real.Angle) : ℝ
--|   The sine of a `Real.Angle`.
-- total

--| def Real.Angle.cos (θ : Real.Angle) : ℝ
--|   The cosine of a `Real.Angle`.
-- total

--| def Real.Angle.toReal (θ : Real.Angle) : ℝ
--|   Convert a `Real.Angle` to a real number in the interval `Ioc (-π) π`.
-- The documented representative in `Ioc (-π) π`.
-- total

--| def Real.Angle.tan (θ : Real.Angle) : ℝ
--|   The tangent of a `Real.Angle`.
-- `sin θ / cos θ`, as `Real.tan`.
declare_well_defined (θ : Real.Angle) : Real.Angle.tan θ if Real.Angle.cos θ ≠ 0

--| def Real.Angle.sign (θ : Real.Angle) : SignType
--|   The sign of a `Real.Angle` is `0` if the angle is `0` or `π`, `1` if the angle is strictly
--|   between `0` and `π` and `-1` is the angle is strictly between `-π` and `0`. It is defined as
--|   the sign of the sine of the angle.
-- `0` at `0` and `π` is documented and honest (the sign of `sin θ`).
-- total

/-! ## Tags of operations not declared in this module -/
