import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Harmonic.EulerMascheroni`

Mirror of `Mathlib.NumberTheory.Harmonic.EulerMascheroni` (see `old/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.Harmonic.EulerMascheroni`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Real.eulerMascheroniSeq (n : ℕ) : ℝ
--|   The sequence with `n`-th term `harmonic n - log (n + 1)`.

--| def Real.eulerMascheroniSeq' (n : ℕ) : ℝ
--|   The sequence with `n`-th term `harmonic n - log n`. We use a junk value for `n = 0`, in order
--|   to have the sequence be strictly decreasing.
declare_well_defined (n : ℕ) : Real.eulerMascheroniSeq' n if n ≠ 0

--| def Real.eulerMascheroniConstant : ℝ
--|   The Euler-Mascheroni constant `γ`.

/-! ## Tags of operations not declared in this module -/
