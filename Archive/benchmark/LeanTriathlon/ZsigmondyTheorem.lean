/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `ZsigmondyTheorem`

Mirrored from `LiveLeanTriathlonSorry/ZsigmondyTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[well_defined for body]
def IsPrimitivePrimeDivisor (a b n p : Nat) : Prop :=
  Nat.Prime p
    ∧ p ∣ a ^ n - b ^ n
    ∧ ∀ k : Nat, 1 ≤ k → k < n → ¬(p ∣ a ^ k - b ^ k)

@[AMS 11]
theorem zsigmondy_theorem
    (a b n : Nat)
    (hab_coprime : Nat.Coprime a b)
    (ha_gt_b : b < a)
    (hb_pos : 0 < b)
    (hn : 2 ≤ n)
    (hexc1 : ¬(n = 2 ∧ (a + b).isPowerOfTwo))
    (hexc2 : ¬(a = 2 ∧ b = 1 ∧ n = 6)) :
    ∃ p, IsPrimitivePrimeDivisor a b n p := by sorry

#well_defined_obligations zsigmondy_theorem
prove_well_defined zsigmondy_theorem by
  wd_unfold
  exact ⟨Nat.pow_le_pow_left ha_gt_b.le _, fun _ _ k _ _ => Nat.pow_le_pow_left ha_gt_b.le k⟩

end Main
