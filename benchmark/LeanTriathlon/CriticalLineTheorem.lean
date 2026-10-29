/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/CriticalLineTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `CriticalLineTheorem`

Mirrored from `LiveLeanTriathlonSorry/CriticalLineTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Set

@[AMS 11]
theorem critical_line : {s : ℂ | riemannZeta s = 0 ∧ s.re = 1 / 2}.Infinite := by sorry

-- refactored: see `critical_line.refactored` (certified) and `critical_line.iff_refactored`.
-- order: `riemannZeta s` comes before the guard `s.re = 1 / 2`, which excludes the pole `s = 1`.
-- Harmless: `s = 1` fails `s.re = 1 / 2` whatever the junk value `riemannZeta 1` is.
#well_defined_obligations critical_line
attribute [well_defined] critical_line

/-- `critical_line` without junk values: the guard `s.re = 1 / 2` comes first. Equivalent to
`critical_line` (`critical_line.iff_refactored`). -/
theorem critical_line.refactored : {s : ℂ | s.re = 1 / 2 ∧ riemannZeta s = 0}.Infinite := by sorry

#well_defined_obligations critical_line.refactored
attribute [well_defined by
  all_goals (rintro rfl; norm_num at h)
  ] critical_line.refactored

theorem critical_line.iff_refactored :
    type_of% critical_line ↔ type_of% critical_line.refactored := by
  simp only [and_comm]

end Main
