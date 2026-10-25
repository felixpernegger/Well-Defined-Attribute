/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `JacobiFourSquareTheorem`

Mirrored from `LiveLeanTriathlonSorry/JacobiFourSquareTheorem/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

@[AMS 11]
theorem jacobi (n : ℕ) (hn : 0 < n) : {a : Fin 4 → ℤ | (↑n : ℤ) = ∑ i : Fin 4, (a i)^2}.ncard
    = 8 * ∑' m : {m : ℕ | m ∣ n ∧ ¬ 4 ∣ m}, m.val := by sorry

#well_defined_obligations jacobi
prove_well_defined jacobi

end Main
