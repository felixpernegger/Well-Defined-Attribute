/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä and Numina team
-/

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.Portmanteau
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `ContinuousMappingLaw`

Mirrored from `LiveLeanTriathlonSorry/ContinuousMappingLaw/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open MeasureTheory ProbabilityTheory Filter Topology ENNReal NNReal

open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]

variable {Ps : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X}

variable {X₀ : Set X} {g : X → Y}

@[AMS 60]
theorem ProbabilityMeasure.tendsto_map_of_forall_continuousAt
    (g_cont : ∀ x ∈ X₀, ContinuousAt g x) (g_mble : Measurable g)
    (P_supp : ∀ᵐ x ∂(P.toMeasure), x ∈ X₀) (Ps_lim : Tendsto Ps atTop (𝓝 P)) :
    -- ported: `ProbabilityMeasure.map` takes the function now, not its `AEMeasurable` proof.
    Tendsto (fun n ↦ (Ps n).map g) atTop (𝓝 (P.map g)) := by sorry

#well_defined_obligations ProbabilityMeasure.tendsto_map_of_forall_continuousAt
prove_well_defined ProbabilityMeasure.tendsto_map_of_forall_continuousAt by
  all_goals exact g_mble.aemeasurable

end Main
