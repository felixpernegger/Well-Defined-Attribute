/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Mathlib.RingTheory.Polynomial.Pochhammer
public import LiveLeanTriathlonSorry.Mathlib.RingTheory.Binomial
public import LiveLeanTriathlonSorry.Mathlib.Data.Fin.Tuple.Sort
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/Worpitzky.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `Worpitzky`

Mirrored from `LiveLeanTriathlonSorry/Worpitzky/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

universe u v
noncomputable section

open Nat Function Set Equiv Fin

@[well_defined _ x1 if [∀ (n_1 : ℕ), n = n_1.succ → ∀ (p : Equiv.Perm (Fin (n_1 + (1 : ℕ)))), Set.Finite (α := Fin n_1) {s : Fin n_1 | LT.lt (α := Fin (n_1 + (1 : ℕ))) ((p : Fin (n_1 + (1 : ℕ)) → Fin (n_1 + (1 : ℕ))) s.castSucc : Fin (n_1 + (1 : ℕ))) ((p : Fin (n_1 + (1 : ℕ)) → Fin (n_1 + (1 : ℕ))) s.succ : Fin (n_1 + (1 : ℕ)))}]
  by all_goals try wd_conds]
def S : (n : ℕ) → ℕ → Set (Perm (Fin n))
  | zero => fun k ↦ if k = 0 then univ else ∅
  | (Nat.succ n) =>
    fun k ↦
    {p : Perm (Fin (n + 1)) | {s : (Fin n) | p s.castSucc < p s.succ}.ncard = k}

@[well_defined x0 x1 if [well_defined% (S x0 x1),
    (S x0 x1).Finite]
  by all_goals try wd_conds]
def EulerianNumber : ℕ → ℕ → ℕ :=
  fun n k ↦ (S n k).ncard

variable {R : Type u} [Ring R] [BinomialRing R]

@[AMS 05]
theorem worpitzky (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (↑(EulerianNumber n k) : R) * Ring.choose (x + k) n = x ^ n := by sorry

#well_defined_obligations worpitzky
attribute [well_defined by
  all_goals intros
  all_goals first
    | exact Set.toFinite _
    | exact ⟨fun _ _ _ => Set.toFinite _, Set.toFinite _⟩
  ] worpitzky

end

end Main
