/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/ProthTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `ProthTheorem`

Mirrored from `LiveLeanTriathlonSorry/ProthTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat

universe u

@[well_defined]
def IsProth (n : ℕ) : Prop :=
  ∃ k a : ℕ, Odd k ∧ k < 2 ^ a ∧ n = k * 2 ^ a + 1

@[AMS 11]
theorem proth {n : ℕ} (h : IsProth n) : n.Prime ↔ ∃ a : ℕ, a ^ ((n - 1) / 2) ≡ -1 [ZMOD n] := by sorry

#well_defined_obligations proth
attribute [well_defined by
  · obtain ⟨k, a, -, -, rfl⟩ := h
    omega
  · -- `k` odd and `k < 2 ^ a` force `a ≥ 1`.
    obtain ⟨k, a, hk, hka, rfl⟩ := h
    have ha : a ≠ 0 := by rintro rfl; simp at hka; subst hka; simp at hk
    simpa using Dvd.dvd.mul_left (dvd_pow_self 2 ha) k
  ] proth

end Main
