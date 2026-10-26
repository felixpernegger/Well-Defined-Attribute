/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import LiveLeanTriathlonSorry.Mathlib.NumberTheory.FactorisationProperties
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/NonSquareFreeWeird.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `NonSquareFreeWeird`

Mirrored from `LiveLeanTriathlonSorry/NonSquareFreeWeird/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat ArithmeticFunction.sigma

section Definitions

@[well_defined if [n ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def Nat.oddPart (n : ℕ) : ℕ := ordCompl[2] n

-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (n : ℕ) : n.oddPart if n ≠ 0 := by
-- |   intro n; wd_unfold
-- |   exact ⟨fun h => h.1, fun h => ⟨h, Nat.ordProj_dvd n 2, by positivity⟩⟩

end Definitions

section HelperLemmas

end HelperLemmas

section MainTheorem

@[AMS 11]
theorem weird_squarefree_infinite : ∀ N, ∃ n > N, Weird n ∧ ¬ Squarefree (n.oddPart) := by sorry

#well_defined_obligations weird_squarefree_infinite
attribute [well_defined by
  rintro rfl
  simp [Nat.Weird, Nat.Abundant] at h
  ] weird_squarefree_infinite

end MainTheorem

end Main
