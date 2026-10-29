/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/LinnikTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `LinnikTheorem`

Mirrored from `LiveLeanTriathlonSorry/LinnikTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat

/--
The least prime in the progression a, a + d, a + 2d, ... (or zero if no such prime exists).
-/
@[well_defined if [Set.Nonempty (α := ℕ) ({x : ℕ | ∃ (k : ℕ), a + k * d = x} ∩ {p : ℕ | Nat.Prime p}),
    BddBelow (α := ℕ) ({x : ℕ | ∃ (k : ℕ), a + k * d = x} ∩ {p : ℕ | Nat.Prime p})]
  by all_goals try wd_conds]
noncomputable def p (a d : ℕ) : ℕ := sInf ({a + k * d | k : ℕ} ∩ {p | p.Prime})

@[AMS 11]
theorem linnik : ∃ c L : ℝ, ∀ ⦃a d : ℕ⦄,
      0 < a → a < d → a.Coprime d → p a d ≤ c * (↑d : ℝ) ^ L := by sorry

#well_defined_obligations linnik
attribute [well_defined by
  · -- Dirichlet: a prime `q > a` with `q ≡ a [MOD d]`, so `q = a + k * d`.
    rename_i ha had hcop
    haveI : NeZero d := ⟨by omega⟩
    have hu : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr hcop
    obtain ⟨q, hqa, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu a
    have hmod : a ≡ q [MOD d] := ((ZMod.natCast_eq_natCast_iff' q a d).mp hqmod).symm
    have hdvd : d ∣ q - a := (Nat.modEq_iff_dvd' hqa.le).mp hmod
    exact ⟨q, ⟨(q - a) / d, by rw [Nat.div_mul_cancel hdvd]; omega⟩, hq⟩
  · exact OrderBot.bddBelow _
  · rename_i had _
    intro hd
    exact absurd (Nat.cast_eq_zero.mp hd) (by omega)
  ] linnik

end Main
