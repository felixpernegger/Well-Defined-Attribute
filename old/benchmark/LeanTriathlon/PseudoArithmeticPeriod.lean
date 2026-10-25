/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `PseudoArithmeticPeriod`

Mirrored from `LiveLeanTriathlonSorry/PseudoArithmeticPeriod/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[well_defined for body]
noncomputable def A002326 (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (2 * n + 1) ∣ 2 ^ m - 1}

@[well_defined for body]
noncomputable abbrev a := A002326

@[well_defined for body]
noncomputable def A179382 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 1 => ∑ j ∈ Finset.range (a n), (2 ^ j % (2 * n + 1)) % 2

@[well_defined for body]
noncomputable abbrev b := A179382

@[AMS 11]
theorem smallest_period_div {n : ℕ} (hn : 0 < n) :
    (↑(b (n + 1)) : ℝ) = (2 * n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (a n), (2 ^ j % (2 * n + 1)) := by sorry

#well_defined_obligations smallest_period_div
prove_well_defined smallest_period_div

end Main
