/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `RobinTheorem`

Mirrored from `LiveLeanTriathlonSorry/RobinTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open ArithmeticFunction.sigma Real

@[AMS 11]
theorem robin : RiemannHypothesis ↔ ∀ n > 5040,
    σ 1 n < exp (eulerMascheroniConstant) * n * log (log n) := by sorry

#well_defined_obligations robin
prove_well_defined robin by
  all_goals first | wd_arith | wd_lt_tactics

end Main
