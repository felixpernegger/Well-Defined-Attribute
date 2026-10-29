/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import LiveLeanTriathlonSorry.Mathlib.Data.ENNReal.Operations
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/RothTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `RothTheorem`

Mirrored from `LiveLeanTriathlonSorry/RothTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open ENNReal NNReal Set

@[well_defined]
noncomputable def IrrationalityMeasure (x : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofNNReal '' {r : ℝ≥0 | LiouvilleWith r.toReal x})

-- port: old needed a `well_defined_iff … if []` here (the set is nonempty, as every `x` is Liouville
-- with exponent `1`, and bounded in the complete lattice `ℝ≥0∞`); with the current tags `sSup` in
-- `ℝ≥0∞` is total, so the definition passes without it.

theorem irrationalityMeasure_of_liouville {x : ℝ} (hx : Liouville x) :
      IrrationalityMeasure x = ⊤ := by sorry

theorem irrationalityMeasure_ge_one (x : ℝ) :
      1 ≤ IrrationalityMeasure x := by sorry

@[AMS 11]
theorem roth {x : ℝ} (hx_irr : Irrational x) (hx_alg : IsAlgebraic ℚ x) :
    IrrationalityMeasure x = 2 := sorry

#well_defined_obligations roth
attribute [well_defined] roth

end Main
