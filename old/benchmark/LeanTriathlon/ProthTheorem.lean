/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `ProthTheorem`

Mirrored from `LiveLeanTriathlonSorry/ProthTheorem/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat

universe u

@[well_defined for body]
def IsProth (n : ℕ) : Prop :=
  ∃ k a : ℕ, Odd k ∧ k < 2 ^ a ∧ n = k * 2 ^ a + 1

@[AMS 11]
theorem proth {n : ℕ} (h : IsProth n) : n.Prime ↔ ∃ a : ℕ, a ^ ((n - 1) / 2) ≡ -1 [ZMOD n] := by sorry

#well_defined_obligations proth
prove_well_defined proth

end Main
