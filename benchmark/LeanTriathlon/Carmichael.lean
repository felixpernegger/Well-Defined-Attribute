/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/Carmichael.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `Carmichael`

Mirrored from `LiveLeanTriathlonSorry/Carmichael/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat Int

-- ported: recursive, so explicit conditions instead of `for body`, certified below.
def U (p q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => p * U p q (n + 1) - q * U p q n

#well_defined_obligations U
attribute [well_defined] U

@[AMS 11]
theorem carmichael {p q : ℤ} {n : ℕ}
    (hn : n ∉ ({1, 2, 6} : Set ℕ))
    (hn12 : n ≠ 12 ∨ (p ≠ 1 ∧ p ≠ -1) ∨ q ≠ -1)
    (hpq : IsCoprime p q)
    (hpq_disc : 0 < p ^ 2 - 4 * q)
    (hpq' : p ≠ 0) (hq : q ≠ 0) :
    (∃ r : ℕ, r.Prime ∧ (↑r : ℤ) ∣ U p q n ∧ ∀ m > 0, m < n → ¬ (↑r : ℤ) ∣ U p q m ) := by sorry

#well_defined_obligations carmichael
attribute [well_defined] carmichael

end Main
