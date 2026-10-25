/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `BrunTitchmarshTheorem`

Mirrored from `LiveLeanTriathlonSorry/BrunTitchmarshTheorem/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

@[AMS 11]
theorem brunTitchmarsh {x q a : ℕ} (ha : a < q) (hq : q < x) :
    {m ∈ Finset.range (x + 1) | m.Prime ∧ a = m%q}.card
      < 2 * x / (φ q * Real.log (x / (q : ℝ))) := by sorry

#well_defined_obligations brunTitchmarsh
prove_well_defined brunTitchmarsh

end Main
