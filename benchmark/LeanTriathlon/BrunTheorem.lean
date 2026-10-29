/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/BrunTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BrunTheorem`

Mirrored from `LiveLeanTriathlonSorry/BrunTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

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
