/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Int.Star
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import LiveLeanTriathlonSorry.Mathlib.NumberTheory.FactorisationProperties
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/NonSquareFreeWeird.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `NonSquareFreeWeird`

Mirrored from `LiveLeanTriathlonSorry/NonSquareFreeWeird/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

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
