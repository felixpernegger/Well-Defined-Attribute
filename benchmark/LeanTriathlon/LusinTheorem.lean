/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/LusinTheorem.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `LusinTheorem`

Mirrored from `LiveLeanTriathlonSorry/LusinTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Set Function MeasureTheory

@[AMS 26]
theorem lusin {a b ε : ℝ} (ab : a < b) {f : ℝ → ℂ} (f_meas : Measurable f) (εp : 0 < ε) :
    ∃ E ⊆ Icc a b, IsCompact E ∧ Continuous (restrict E f) ∧ b - a - ε < (volume E).toReal := by sorry

#well_defined_obligations lusin
attribute [well_defined by
  exact (by assumption : IsCompact E).measure_lt_top.ne
  ] lusin

end Main
