/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `CasoratiWeierstrass`

Mirrored from `LiveLeanTriathlonSorry/CasoratiWeierstrass/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Complex Set Metric Filter Topology

@[well_defined for body]
def IsolatedUnremovableSingularity (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ s ∈ 𝓝 c, DifferentiableOn ℂ f (s \ {c})
    ∧ (¬∃ g : ℂ → ℂ, EqOn f g (s \ {c}) ∧ DifferentiableAt ℂ g c)

@[well_defined for body]
def EssentialSingularity (f : ℂ → ℂ) (c : ℂ) : Prop :=
  IsolatedUnremovableSingularity f c ∧ ¬∀ M, ∃ ε > 0, ∀ z, z ≠ c → dist z c < ε → M ≤ ‖f z‖

@[AMS 30]
theorem casorati_weierstrass (f : ℂ → ℂ) {s : Set ℂ} {c : ℂ}
    (hess : EssentialSingularity f c)
    (hc : s ∈ 𝓝 c) (hd : DifferentiableOn ℂ f (s \ {c})) :
    Dense (f '' s) := by sorry

#well_defined_obligations casorati_weierstrass
prove_well_defined casorati_weierstrass by
  all_goals wd_lt_tactics

end Main
