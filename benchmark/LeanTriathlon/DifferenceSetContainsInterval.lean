/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä, Bolton Bailey, ...
-/

import Mathlib.Order.CompletePartialOrder
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LiveLeanTriathlonSorry.Mathlib.Data.Set.Lattice
import LiveLeanTriathlonSorry.Mathlib.Topology.Connected.Basic
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/DifferenceSetContainsInterval.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `DifferenceSetContainsInterval`

Mirrored from `LiveLeanTriathlonSorry/DifferenceSetContainsInterval/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Real Set Pointwise MeasureTheory

section BackgroundLemmas

end BackgroundLemmas

section MainTheorem

@[AMS 28]
theorem exists_Ioo_subset_diff_self_of_measure_pos {A : Set ℝ}
    (A_mble : MeasurableSet A) (A_pos : 0 < volume A) :
    ∃ δ > 0, Ioo (-δ) δ ⊆ A - A := by sorry

#well_defined_obligations exists_Ioo_subset_diff_self_of_measure_pos
attribute [well_defined] exists_Ioo_subset_diff_self_of_measure_pos

end MainTheorem

end Main
