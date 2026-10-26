/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/PicardTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `PicardTheorem`

Mirrored from `LiveLeanTriathlonSorry/PicardTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Function Set

@[AMS 30]
theorem picard {f : ℂ → ℂ} (f_diff : Differentiable ℂ f) (f_ne_const : ∀ a : ℂ, ∃ b : ℂ, f b ≠ a) :
    ∃ x : ℂ, {x}ᶜ ⊆ range f := by sorry

#well_defined_obligations picard
attribute [well_defined] picard

end Main
