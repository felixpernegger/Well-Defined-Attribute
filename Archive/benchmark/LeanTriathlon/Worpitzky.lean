/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Mathlib.RingTheory.Polynomial.Pochhammer
import LiveLeanTriathlonSorry.Mathlib.RingTheory.Binomial
import LiveLeanTriathlonSorry.Mathlib.Data.Fin.Tuple.Sort
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `Worpitzky`

Mirrored from `LiveLeanTriathlonSorry/Worpitzky/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

universe u v
noncomputable section

open Nat Function Set Equiv Fin

@[well_defined for body]
def S : (n : ℕ) → ℕ → Set (Perm (Fin n))
  | zero => fun k ↦ if k = 0 then univ else ∅
  | (Nat.succ n) =>
    fun k ↦
    {p : Perm (Fin (n + 1)) | {s : (Fin n) | p s.castSucc < p s.succ}.ncard = k}

@[well_defined for body]
def EulerianNumber : ℕ → ℕ → ℕ :=
  fun n k ↦ (S n k).ncard

variable {R : Type u} [Ring R] [BinomialRing R]

@[AMS 05]
theorem worpitzky (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (↑(EulerianNumber n k) : R) * Ring.choose (x + k) n = x ^ n := by sorry

#well_defined_obligations worpitzky
prove_well_defined worpitzky by
  intro k _
  wd_unfold
  exact ⟨fun _ _ _ => Set.toFinite _, Set.toFinite _⟩

end

end Main
