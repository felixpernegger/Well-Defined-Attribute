/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/CasoratiWeierstrass.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `CasoratiWeierstrass`

Mirrored from `LiveLeanTriathlonSorry/CasoratiWeierstrass/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Complex Set Metric Filter Topology

@[well_defined]
def IsolatedUnremovableSingularity (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ s ∈ 𝓝 c, DifferentiableOn ℂ f (s \ {c})
    ∧ (¬∃ g : ℂ → ℂ, EqOn f g (s \ {c}) ∧ DifferentiableAt ℂ g c)

@[well_defined if [IsolatedUnremovableSingularity f c → ∀ ε > (0 : ℝ), ∀ (z : ℂ), z ≠ c → dist z c < ε → (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) (f z)]
  by all_goals try wd_conds]
def EssentialSingularity (f : ℂ → ℂ) (c : ℂ) : Prop :=
  IsolatedUnremovableSingularity f c ∧ ¬∀ M, ∃ ε > 0, ∀ z, z ≠ c → dist z c < ε → M ≤ ‖f z‖

@[AMS 30]
theorem casorati_weierstrass (f : ℂ → ℂ) {s : Set ℂ} {c : ℂ}
    (hess : EssentialSingularity f c)
    (hc : s ∈ 𝓝 c) (hd : DifferentiableOn ℂ f (s \ {c})) :
    Dense (f '' s) := by sorry

#well_defined_obligations casorati_weierstrass
attribute [well_defined by
  all_goals wd_lt_tactics
  ] casorati_weierstrass

end Main
