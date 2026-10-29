/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/ZsigmondyTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `ZsigmondyTheorem`

Mirrored from `LiveLeanTriathlonSorry/ZsigmondyTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

@[well_defined if [b ^ n ≤ a ^ n,
    Nat.Prime p → p ∣ a ^ n - b ^ n → ∀ (k : ℕ), (1 : ℕ) ≤ k → k < n → b ^ k ≤ a ^ k]
  by all_goals try wd_conds]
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
attribute [well_defined by
  all_goals intros
  all_goals exact Nat.pow_le_pow_left ha_gt_b.le _
  ] zsigmondy_theorem

end Main
