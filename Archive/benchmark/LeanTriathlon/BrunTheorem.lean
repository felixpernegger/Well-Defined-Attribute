/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `BrunTheorem`

Mirrored from `LiveLeanTriathlonSorry/BrunTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

@[well_defined for body]
def TwinPrimes : Set ℕ :=
  {p | p.Prime ∧ (p + 2).Prime}

open Classical in

@[AMS 11]
theorem brun : Summable (fun n ↦ if n ∈ TwinPrimes then 1 / (n : ℝ) else 0) := by sorry

#well_defined_obligations brun
prove_well_defined brun by
  exact Nat.cast_ne_zero.mpr h.1.ne_zero

end Main
