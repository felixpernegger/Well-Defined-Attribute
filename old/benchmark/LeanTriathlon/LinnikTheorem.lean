/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `LinnikTheorem`

Mirrored from `LiveLeanTriathlonSorry/LinnikTheorem/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

/--
The least prime in the progression a, a + d, a + 2d, ... (or zero if no such prime exists).
-/
@[well_defined for body]
noncomputable def p (a d : ℕ) : ℕ := sInf ({a + k * d | k : ℕ} ∩ {p | p.Prime})

@[AMS 11]
theorem linnik : ∃ c L : ℝ, ∀ ⦃a d : ℕ⦄,
      0 < a → a < d → a.Coprime d → p a d ≤ c * (↑d : ℝ) ^ L := by sorry

#well_defined_obligations linnik
prove_well_defined linnik

end Main
