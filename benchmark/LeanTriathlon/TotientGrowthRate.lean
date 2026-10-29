/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/TotientGrowthRate.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `TotientGrowthRate`

Mirrored from `LiveLeanTriathlonSorry/TotientGrowthRate/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open ENNReal NNReal

open Filter Set Topology Nat Real

@[AMS 11]
theorem totient_lower_bound {n : ℕ} (hn : 2 < n) :
    ↑n / (rexp eulerMascheroniConstant * Real.log (Real.log ↑n) + 3 / Real.log (Real.log ↑n))
      < (↑(φ n) : ℝ) := by sorry

#well_defined_obligations totient_lower_bound
attribute [well_defined by
  all_goals try first | wd_arith | wd_lt_tactics
  all_goals
    -- `n ≥ 3 > e`, so `log (log n) > 0`.
    have h1 : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_pos h1
    first
      | exact h2.ne'
      | exact (add_pos (mul_pos (Real.exp_pos _) h2) (div_pos (by norm_num) h2)).ne'
  ] totient_lower_bound

end Main
