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
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `NonSquareFreeWeird`

Mirrored from `LiveLeanTriathlonSorry/NonSquareFreeWeird/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat ArithmeticFunction.sigma

section Definitions

@[well_defined for body]
def Nat.oddPart (n : ℕ) : ℕ := ordCompl[2] n

well_defined_iff (n : ℕ) : n.oddPart if n ≠ 0 := by
  intro n; wd_unfold
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.ordProj_dvd n 2, by positivity⟩⟩

end Definitions

section HelperLemmas

end HelperLemmas

section MainTheorem

@[AMS 11]
theorem weird_squarefree_infinite : ∀ N, ∃ n > N, Weird n ∧ ¬ Squarefree (n.oddPart) := by sorry

#well_defined_obligations weird_squarefree_infinite
prove_well_defined weird_squarefree_infinite by
  rintro rfl
  simp [Nat.Weird, Nat.Abundant] at h

end MainTheorem

end Main
