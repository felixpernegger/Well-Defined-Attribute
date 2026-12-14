/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

/-! # LeanTriathlon: `PicardTheorem`

Mirrored from `LiveLeanTriathlonSorry/PicardTheorem/All.lean`, then maintained by hand (edits marked
`-- ported:`). See `benchmark/README.md` for the source and the markers, and
`benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Function Set

@[AMS 30]
theorem picard {f : ℂ → ℂ} (f_diff : Differentiable ℂ f) (f_ne_const : ∀ a : ℂ, ∃ b : ℂ, f b ≠ a) :
    ∃ x : ℂ, {x}ᶜ ⊆ range f := by sorry

#well_defined_obligations picard
attribute [well_defined] picard

end Main
