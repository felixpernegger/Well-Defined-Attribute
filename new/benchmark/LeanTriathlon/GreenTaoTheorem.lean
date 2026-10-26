/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/GreenTaoTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `GreenTaoTheorem`

Mirrored from `LiveLeanTriathlonSorry/GreenTaoTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 11]
theorem Nat.Prime.greenTao (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, (a + i * d).Prime := by sorry

#well_defined_obligations Nat.Prime.greenTao
attribute [well_defined] Nat.Prime.greenTao

end Main
