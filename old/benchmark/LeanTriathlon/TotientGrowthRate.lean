/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `TotientGrowthRate`

Mirrored from `LiveLeanTriathlonSorry/TotientGrowthRate/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open ENNReal NNReal

open Filter Set Topology Nat Real

@[AMS 11]
theorem totient_lower_bound {n : ℕ} (hn : 2 < n) :
    ↑n / (rexp eulerMascheroniConstant * Real.log (Real.log ↑n) + 3 / Real.log (Real.log ↑n))
      < (↑(φ n) : ℝ) := by sorry

#well_defined_obligations totient_lower_bound
prove_well_defined totient_lower_bound

end Main
