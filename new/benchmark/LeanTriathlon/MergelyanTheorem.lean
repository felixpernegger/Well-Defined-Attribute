/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/MergelyanTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `MergelyanTheorem`

Mirrored from `LiveLeanTriathlonSorry/MergelyanTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 30]
theorem mergelyan {K : Set ℂ} (K_compact : IsCompact K) (K_conn : IsConnected Kᶜ)
    {f : ℂ → ℂ} (f_cont : ContinuousOn f K) (f_diff : DifferentiableOn ℂ f (interior K)) :
    ∀ ε > 0, ∃ p : Polynomial ℂ, ∀ x ∈ K, ‖f x - p.eval x‖ₑ < ε := by sorry

#well_defined_obligations mergelyan
attribute [well_defined] mergelyan

end Main
