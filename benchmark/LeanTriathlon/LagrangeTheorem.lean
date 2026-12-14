/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

/-! # LeanTriathlon: `LagrangeTheorem`

Mirrored from `LiveLeanTriathlonSorry/LagrangeTheorem/All.lean`, then maintained by hand (edits
marked `-- ported:`). See `benchmark/README.md` for the source and the markers, and
`benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Polynomial Nat

@[AMS 11]
theorem lagrange {p : ℕ} (hp : p.Prime) {f : Polynomial ℤ} (h : ∃ n : ℕ, ¬ (↑p : ℤ) ∣ f.coeff n):
    {n : ℕ | n < p ∧ ↑p ∣ eval (↑n : ℤ) f}.ncard ≤ f.natDegree := sorry

#well_defined_obligations lagrange
attribute [well_defined by
  · exact (Set.finite_Iio p).subset fun n hn => hn.1
  · rintro rfl
    obtain ⟨n, hn⟩ := h
    simp at hn
  ] lagrange

end Main
