module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import all Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.NumberTheory.Harmonic.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Harmonic.EulerMascheroni`

Mirror of `Mathlib.NumberTheory.Harmonic.EulerMascheroni` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.Harmonic.EulerMascheroni`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.eulerMascheroniSeq (n : ℕ) : ℝ
--|   The sequence with `n`-th term `harmonic n - log (n + 1)`.
-- `eulerMascheroniSeq 0 = 0 - log 1 = 0` is the honest value.
-- total

--| def Real.eulerMascheroniSeq' (n : ℕ) : ℝ
--|   The sequence with `n`-th term `harmonic n - log n`. We use a junk value for `n = 0`, in order
--|   to have the sequence be strictly decreasing.
declare_well_defined (n : ℕ) : Real.eulerMascheroniSeq' n if n ≠ 0 by
  · exact_mod_cast Nat.pos_of_ne_zero h_wd

--| def Real.eulerMascheroniConstant : ℝ
--|   The Euler-Mascheroni constant `γ`.
-- A `limUnder` of a convergent sequence (`tendsto_eulerMascheroniSeq`).
-- total

/-! ## Tags of operations not declared in this module -/
