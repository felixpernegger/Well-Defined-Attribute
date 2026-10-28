/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `LevitzkyTheorem`

Mirrored from `LiveLeanTriathlonSorry/LevitzkyTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[well_defined for body]
def Ideal.IsNil {R : Type*} [Ring R] (I : Ideal R) : Prop :=
  ∀ (x : R), x ∈ I → IsNilpotent x

@[AMS 17]
theorem levitzky_theorem {R : Type*} [Ring R]
    [IsNoetherianRing (MulOpposite R)]
    (I : Ideal R) (hnil : I.IsNil) :
    IsNilpotent I := by sorry

#well_defined_obligations levitzky_theorem
prove_well_defined levitzky_theorem

end Main
