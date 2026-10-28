/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Tactic.Attr.Register
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/HurwitzApproximation.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `HurwitzApproximation`

Mirrored from `LiveLeanTriathlonSorry/HurwitzApproximation/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Real GenContFract Set
noncomputable section

@[AMS 11]
theorem hurwitz_approximation (ξ : ℝ) (hξ : Irrational ξ) :
    { q : ℚ | |ξ - q| < 1 / (sqrt 5 * q.den ^ 2) }.Infinite := by sorry

#well_defined_obligations hurwitz_approximation
attribute [well_defined by
  all_goals wd_arith
  ] hurwitz_approximation

end

end Main
