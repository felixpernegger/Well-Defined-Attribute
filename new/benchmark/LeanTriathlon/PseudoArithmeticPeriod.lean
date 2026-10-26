/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/PseudoArithmeticPeriod.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `PseudoArithmeticPeriod`

Mirrored from `LiveLeanTriathlonSorry/PseudoArithmeticPeriod/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[well_defined]
noncomputable def A002326 (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (2 * n + 1) ∣ 2 ^ m - 1}

-- The multiplicative order of `2` modulo the odd `2 * n + 1` exists (Euler).
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (n : ℕ) : A002326 n if [] := by
-- |   intro n; wd_unfold
-- |   simp only [iff_true]
-- |   refine ⟨fun m _ => Nat.one_le_two_pow, ?_, OrderBot.bddBelow _⟩
-- |   have hcop : Nat.Coprime 2 (2 * n + 1) := Nat.coprime_two_left.mpr (odd_two_mul_add_one n)
-- |   refine ⟨Nat.totient (2 * n + 1), Nat.totient_pos.mpr (by omega), ?_⟩
-- |   exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.pow_totient hcop).symm

@[well_defined]
noncomputable abbrev a := A002326

@[well_defined x0 if [∀ (n : ℕ), x0 = n.succ → ∀ x ∈ Finset.range (a n), (0 : ℕ) < (2 : ℕ) * n + (1 : ℕ) ∧ (0 : ℕ) < (2 : ℕ)]
  by all_goals try wd_conds]
noncomputable def A179382 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 1 => ∑ j ∈ Finset.range (a n), (2 ^ j % (2 * n + 1)) % 2

@[well_defined x0 if [well_defined% (A179382 x0)]
  by all_goals try wd_conds]
noncomputable abbrev b := A179382

@[AMS 11]
theorem smallest_period_div {n : ℕ} (hn : 0 < n) :
    (↑(b (n + 1)) : ℝ) = (2 * n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (a n), (2 ^ j % (2 * n + 1)) := by sorry

#well_defined_obligations smallest_period_div
attribute [well_defined] smallest_period_div

end Main
