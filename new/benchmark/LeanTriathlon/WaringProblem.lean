/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/WaringProblem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `WaringProblem`

Mirrored from `LiveLeanTriathlonSorry/WaringProblem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 11]
theorem waring (n : ℕ) (hn : 0 < n) : ∃ t : ℕ,
    ∀ k, ∃ s : Multiset ℕ, s.card ≤ t ∧ k = (s.map fun i => i ^ n).sum := by sorry

#well_defined_obligations waring
attribute [well_defined] waring

end Main
