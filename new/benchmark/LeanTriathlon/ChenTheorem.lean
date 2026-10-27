/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/ChenTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `ChenTheorem`

Mirrored from `LiveLeanTriathlonSorry/ChenTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Filter Nat

@[AMS 11]
theorem chen : ∀ᶠ n in atTop, ∃ a b : ℕ,
    2 * n = a + b ∧ a.Prime ∧ 1 < b ∧ b.primeFactorsList.length ≤ 2 := by sorry

#well_defined_obligations chen
attribute [well_defined by all_goals try wd_eventually] chen

end Main
