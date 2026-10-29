/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/ChenTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `ChenTheorem`

Mirrored from `LiveLeanTriathlonSorry/ChenTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Filter Nat

@[AMS 11]
theorem chen : ∀ᶠ n in atTop, ∃ a b : ℕ,
    2 * n = a + b ∧ a.Prime ∧ 1 < b ∧ b.primeFactorsList.length ≤ 2 := by sorry

#well_defined_obligations chen
attribute [well_defined by all_goals try wd_eventually] chen

end Main
