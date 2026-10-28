/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.Tactic.Attr.Register
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import LiveLeanTriathlonSorry.Util.Attributes
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.Pointwise
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.InnerRegular
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/BrunnMinkowski.lean` by
-- `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BrunnMinkowski`

Mirrored from `LiveLeanTriathlonSorry/BrunnMinkowski/All.lean` by `Archive/scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

-- ported: the upstream file imports `LiveLeanTriathlonSorry.PrekopaLeindler.All`; its imports are inlined above.

section Main

open Set MeasureTheory Pointwise ENNReal

@[AMS 28]
theorem EuclideanSpace.volume_pow_mul_le {n : ℕ} {a : ℝ} (hn : n ≥ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A.Nonempty ∧ IsCompact A ∧ MeasurableSet A)
    (hB : B.Nonempty ∧ IsCompact B ∧ MeasurableSet B) :
  (volume A) ^ a * (volume B) ^ (1 - a) ≤ volume (a • A + (1 - a) • B) := by sorry

#well_defined_obligations EuclideanSpace.volume_pow_mul_le
attribute [well_defined] EuclideanSpace.volume_pow_mul_le

end Main
