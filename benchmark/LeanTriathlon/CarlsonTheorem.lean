/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/CarlsonTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `CarlsonTheorem`

Mirrored from `LiveLeanTriathlonSorry/CarlsonTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Real

@[AMS 30]
theorem carlson {f : ℂ → ℂ} (f_diff : Differentiable ℂ f)
    (f_bound : ∃ C t : ℝ, ∀ x : ℂ, ‖f x‖ ≤ C * rexp (t * ‖x‖))
    (f_bound' : ∃ C c : ℝ, c < π ∧ ∀ x : ℝ, ‖f (.I * x)‖ ≤ C * rexp (c * |x|))
    (f_nat : ∀ n : ℕ, f n = 0): f = 0 := by sorry

#well_defined_obligations carlson
attribute [well_defined by
  all_goals wd_lt_tactics
  ] carlson

end Main
