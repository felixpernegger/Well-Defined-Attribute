/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/BorsukUlamTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BorsukUlamTheorem`

Mirrored from `LiveLeanTriathlonSorry/BorsukUlamTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Metric

@[well_defined]
abbrev UnitNDimensionalSphere (n : ℕ) := sphere (0 : (Fin (n + 1) → ℝ)) 1

@[AMS 54]
theorem borsuk_ulam (n : ℕ) {g : UnitNDimensionalSphere n → Fin n → ℝ}
    (hg : ∀ x : UnitNDimensionalSphere n, g (-x) = -g x) (cont : Continuous g):
    ∃ x : UnitNDimensionalSphere n, g x = 0 := by sorry

#well_defined_obligations borsuk_ulam
attribute [well_defined] borsuk_ulam

end Main
