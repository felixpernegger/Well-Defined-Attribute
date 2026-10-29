/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/BeckmanQuarlesTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BeckmanQuarlesTheorem`

Mirrored from `LiveLeanTriathlonSorry/BeckmanQuarlesTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

@[AMS 51]
theorem beckman_quarles {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hd : 2 ≤ d)
  (h : ∀ x y : EuclideanSpace ℝ (Fin d), dist x y = 1 → dist (f x) (f y) = 1) :
  Isometry f := by sorry

#well_defined_obligations beckman_quarles
attribute [well_defined] beckman_quarles

end Main
