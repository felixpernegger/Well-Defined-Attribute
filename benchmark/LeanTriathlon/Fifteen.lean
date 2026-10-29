/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/Fifteen.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `Fifteen`

Mirrored from `LiveLeanTriathlonSorry/Fifteen/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main
noncomputable section

open Matrix

variable {n : ℕ}

@[AMS 11]
theorem fifteen_theorem (M : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : M.IsSymm)
    (hpos : M.PosDef)
    (hrep : ∀ m : ℕ, 0 < m → m ≤ 15 → M.TakesValue m) :
    M.Universal := by sorry

#well_defined_obligations fifteen_theorem
attribute [well_defined] fifteen_theorem

end

end Main
