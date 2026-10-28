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

-- port: ported from `Archive/benchmark/LeanTriathlon/NonSquareFreeWeird.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `NonSquareFreeWeird`

Mirrored from `LiveLeanTriathlonSorry/NonSquareFreeWeird/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat ArithmeticFunction.sigma

section Definitions

-- port: the body's divisibility obligation is proved as in old's `well_defined_iff`.
@[well_defined if [n ≠ (0 : ℕ)]
  by exact Nat.ordProj_dvd n 2]
def Nat.oddPart (n : ℕ) : ℕ := ordCompl[2] n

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
