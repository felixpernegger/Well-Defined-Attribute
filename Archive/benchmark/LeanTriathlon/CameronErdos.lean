/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `CameronErdos`

Mirrored from `LiveLeanTriathlonSorry/CameronErdos/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Set Filter Asymptotics

-- ported: renamed from `IsSumFree`, which `FormalConjecturesForMathlib` (imported through
-- `WellDefinedOldMathlib`) declares as well.
@[well_defined for body]
def IsSumFree' {R : Type*} [Add R] (s : Set R) : Prop :=
  ∀ᵉ (a ∈ s) (b ∈ s) (c ∈ s), a + b ≠ c

@[AMS 05]
theorem cameron_erdos :
    (fun (n : ℕ) ↦ (↑{s : Set ℕ | s ⊆ Finset.range n ∧ IsSumFree' s}.ncard : ℝ))
    =O[atTop] (fun (n : ℕ) ↦ (2 : ℝ) ^ ((↑n : ℝ) / 2)) := by sorry

#well_defined_obligations cameron_erdos
prove_well_defined cameron_erdos by
  exact (Set.Finite.finite_subsets (Finset.range n).finite_toSet).subset fun s hs ↦ hs.1

end Main
