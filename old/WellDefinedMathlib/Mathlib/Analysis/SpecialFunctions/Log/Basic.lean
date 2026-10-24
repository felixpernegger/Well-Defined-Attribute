import Mathlib.Analysis.SpecialFunctions.Log.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic
import WellDefinedMathlib.Mathlib.Analysis.Complex.Trigonometric
import WellDefinedMathlib.Mathlib.Basic.Real.ENatENNReal
import WellDefinedMathlib.Mathlib.Data.EReal.Inv
import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs
import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Log.Basic`

Mirror of `Mathlib.Analysis.SpecialFunctions.Log.Basic` (see `old/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Log.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Real.log (x : ℝ) : ℝ
--|   The real logarithm function, equal to the inverse of the exponential for `x > 0`, to `log |x|`
--|   for `x < 0`, and to `0` for `0`. We use this unconventional extension to `(-∞, 0]` as it gives
--|   the formula `log (x * y) = log x + log y` for all nonzero `x` and `y`, and the derivative of
--|   `log` is `1/x` away from `0`.
declare_well_defined (x : ℝ) : Real.log x if 0 < x

--| def Real.expPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ
--|   `Real.exp` as an `OpenPartialHomeomorph` with `source = univ` and `target = {z | 0 < z}`.
-- total

/-! ## Tags of operations not declared in this module -/
