/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `RiemannSeries`

Mirrored from `LiveLeanTriathlonSorry/RiemannSeries/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

universe u

open Filter Function Topology

@[well_defined for body]
def convergentSeries {α : Type u} [AddCommMonoid α] [TopologicalSpace α] (f : ℕ → α) : Prop :=
    ∃ l : α, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k) atTop (𝓝 l)

@[AMS 40]
theorem riemann_summation_atbot {a : ℕ → ℝ}
    (h : convergentSeries a) (h' : ¬ convergentSeries (fun n ↦ |a n|)) :
    ∃ p : ℕ → ℕ, Bijective p ∧ Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a (p k)) atTop atBot := sorry

#well_defined_obligations riemann_summation_atbot
prove_well_defined riemann_summation_atbot

end Main
