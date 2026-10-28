import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import WellDefinedMathlibNew.Mathlib.Analysis.Calculus.LogDeriv
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlibNew.Mathlib.NumberTheory.Harmonic.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Harmonic.EulerMascheroni`

Mirror of `Mathlib.NumberTheory.Harmonic.EulerMascheroni` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.Harmonic.EulerMascheroni`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Real.eulerMascheroniSeq (n : ℕ) : ℝ
--|   The sequence with `n`-th term `harmonic n - log (n + 1)`.
-- `eulerMascheroniSeq 0 = 0 - log 1 = 0` is the honest value.
-- total

--| def Real.eulerMascheroniSeq' (n : ℕ) : ℝ
--|   The sequence with `n`-th term `harmonic n - log n`. We use a junk value for `n = 0`, in order
--|   to have the sequence be strictly decreasing.
declare_well_defined trusted (n : ℕ) : Real.eulerMascheroniSeq' n if n ≠ 0

--| def Real.eulerMascheroniConstant : ℝ
--|   The Euler-Mascheroni constant `γ`.
-- A `limUnder` of a convergent sequence (`tendsto_eulerMascheroniSeq`).
-- total

/-! ## Tags of operations not declared in this module -/
