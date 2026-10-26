/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/RoucheCapelli.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `RoucheCapelli`

Mirrored from `LiveLeanTriathlonSorry/RoucheCapelli/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Matrix

open Submodule

variable {K : Type*} [Field K]

variable {m n : ℕ}

structure SystemOfLinearEquations (K : Type*) [Field K] (m n : ℕ) where
  A : Matrix (Fin m) (Fin n) K
  b : Fin m → K

@[well_defined]
def AugmentedMatrix {K : Type*} [Field K] {m n : ℕ}
    (sys : SystemOfLinearEquations K m n) : Matrix (Fin m) (Fin (n + 1)) K :=
  Matrix.of (fun i j => if h : j.val < n then sys.A i ⟨j.val, h⟩ else sys.b i)

@[well_defined]
def ColumnSpace {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Submodule K (Fin m → K) :=
  Submodule.span K (Set.range (fun j : Fin n => A.transpose j))

@[well_defined]
noncomputable def MatrixRank {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : ℕ :=
  Module.finrank K (ColumnSpace A)

-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
-- |     MatrixRank A if [] := by
-- |   intros; wd_unfold
-- |   simpa using Module.rank_lt_aleph0 _ _

@[AMS 15]
theorem rouche_capelli {K : Type*} [Field K] {m n : ℕ}
    (sys : SystemOfLinearEquations K m n) :
    (∃ x : Fin n → K, sys.A.mulVec x = sys.b) ↔
    MatrixRank sys.A = MatrixRank (AugmentedMatrix sys) := sorry

#well_defined_obligations rouche_capelli
attribute [well_defined] rouche_capelli

end Main
