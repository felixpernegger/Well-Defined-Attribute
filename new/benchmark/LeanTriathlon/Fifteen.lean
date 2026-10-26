/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/Fifteen.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `Fifteen`

Mirrored from `LiveLeanTriathlonSorry/Fifteen/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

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
