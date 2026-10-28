/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.Data.ENNReal.Operations
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `RothTheorem`

Mirrored from `LiveLeanTriathlonSorry/RothTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open ENNReal NNReal Set

@[well_defined for body]
noncomputable def IrrationalityMeasure (x : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofNNReal '' {r : ℝ≥0 | LiouvilleWith r.toReal x})

-- `ℝ≥0∞` is a complete lattice, and every `x` is Liouville with exponent `1`.
well_defined_iff (x : ℝ) : IrrationalityMeasure x if [] := by
  intro x; wd_unfold
  simp only [iff_true]
  exact ⟨⟨_, 1, by simpa using liouvilleWith_one x, rfl⟩, OrderTop.bddAbove _⟩

theorem irrationalityMeasure_of_liouville {x : ℝ} (hx : Liouville x) :
      IrrationalityMeasure x = ⊤ := by sorry

theorem irrationalityMeasure_ge_one (x : ℝ) :
      1 ≤ IrrationalityMeasure x := by sorry

@[AMS 11]
theorem roth {x : ℝ} (hx_irr : Irrational x) (hx_alg : IsAlgebraic ℚ x) :
    IrrationalityMeasure x = 2 := sorry

#well_defined_obligations roth
prove_well_defined roth

end Main
