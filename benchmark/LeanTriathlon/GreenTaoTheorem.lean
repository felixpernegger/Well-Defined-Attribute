/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

/-! # LeanTriathlon: `GreenTaoTheorem`

Mirrored from `LiveLeanTriathlonSorry/GreenTaoTheorem/All.lean`, then maintained by hand (edits
marked `-- ported:`). See `benchmark/README.md` for the source and the markers, and
`benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

@[AMS 11]
theorem Nat.Prime.greenTao (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, (a + i * d).Prime := by sorry

#well_defined_obligations Nat.Prime.greenTao
attribute [well_defined] Nat.Prime.greenTao

end Main
