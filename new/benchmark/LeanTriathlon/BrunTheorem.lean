/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/BrunTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `BrunTheorem`

Mirrored from `LiveLeanTriathlonSorry/BrunTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

@[well_defined]
def TwinPrimes : Set ℕ :=
  {p | p.Prime ∧ (p + 2).Prime}

open Classical in

@[AMS 11]
theorem brun : Summable (fun n ↦ if n ∈ TwinPrimes then 1 / (n : ℝ) else 0) := by sorry

#well_defined_obligations brun
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  ] brun

end Main
