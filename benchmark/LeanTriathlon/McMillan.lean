/-
Copyright (c) 2026 Krsto Proroković. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Krsto Proroković and Numina Team
-/
module

public import Mathlib.Tactic.Attr.Register
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/McMillan.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `McMillan`

Mirrored from `LiveLeanTriathlonSorry/McMillan/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Background

open scoped BigOperators

universe u

variable {σ : Type*} [Fintype σ] [Nonempty σ]

@[well_defined]
abbrev Code (σ : Type*) := Finset (List σ)

@[well_defined]
def encode (C : Code σ) (ws : List C) : List σ :=
  (ws.map (·.val)).flatten

@[well_defined]
def UniquelyDecodable (C : Code σ) : Prop :=
  Function.Injective (encode C)

@[well_defined if [∀ x ∈ C, HPow.hPow (α := ℚ) (↑(Fintype.card σ) : ℚ) x.length ≠ (0 : ℚ)]
  by all_goals try wd_conds]
def kraftSum (C : Code σ) : ℚ :=
  ∑ w ∈ C, (1 : ℚ) / ((Fintype.card σ : ℚ) ^ w.length)

@[well_defined]
def maxLength (C : Code σ) : ℕ :=
  C.sup List.length

@[well_defined]
def totalLength (C : Code σ) (n : ℕ) (t : Fin n → C) : ℕ :=
  ∑ i, (t i).val.length

@[well_defined]
def tupleEncode (C : Code σ) (n : ℕ) (t : Fin n → C) : List σ :=
  (List.ofFn (fun i => (t i).val)).flatten

end Background

section Main

universe u

variable {σ : Type u} [Fintype σ] [Nonempty σ]

@[AMS 68]
theorem mcmillan (C : Code σ) (hC : UniquelyDecodable C) :
    kraftSum C ≤ 1 := by sorry

#well_defined_obligations mcmillan
attribute [well_defined by
  simp [Fintype.card_ne_zero]
  ] mcmillan

end Main
