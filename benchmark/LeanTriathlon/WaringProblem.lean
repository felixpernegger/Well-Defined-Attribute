/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

/-! # LeanTriathlon: `WaringProblem`

Mirrored from `LiveLeanTriathlonSorry/WaringProblem/All.lean`, then maintained by hand (edits marked
`-- ported:`). See `benchmark/README.md` for the source and the markers, and
`benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

@[AMS 11]
theorem waring (n : ℕ) (hn : 0 < n) : ∃ t : ℕ,
    ∀ k, ∃ s : Multiset ℕ, s.card ≤ t ∧ k = (s.map fun i => i ^ n).sum := by sorry

#well_defined_obligations waring
attribute [well_defined] waring

end Main
