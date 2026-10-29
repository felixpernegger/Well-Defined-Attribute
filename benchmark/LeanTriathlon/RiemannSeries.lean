/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/RiemannSeries.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `RiemannSeries`

Mirrored from `LiveLeanTriathlonSorry/RiemannSeries/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

universe u

open Filter Function Topology

@[well_defined by all_goals try wd_eventually]
def convergentSeries {α : Type u} [AddCommMonoid α] [TopologicalSpace α] (f : ℕ → α) : Prop :=
    ∃ l : α, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k) atTop (𝓝 l)

@[AMS 40]
theorem riemann_summation_atbot {a : ℕ → ℝ}
    (h : convergentSeries a) (h' : ¬ convergentSeries (fun n ↦ |a n|)) :
    ∃ p : ℕ → ℕ, Bijective p ∧ Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a (p k)) atTop atBot := sorry

#well_defined_obligations riemann_summation_atbot
attribute [well_defined by all_goals try wd_eventually] riemann_summation_atbot

end Main
