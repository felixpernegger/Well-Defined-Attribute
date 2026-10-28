/-
Copyright (c) 2026 Krsto Proroković. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Krsto Proroković and Numina Team
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Attr.Register
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `Kraft`

Mirrored from `LiveLeanTriathlonSorry/Kraft/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Background

open scoped BigOperators

universe u

namespace Kraft

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

@[well_defined for body]
abbrev Code (σ : Type*) := Finset (List σ)

@[well_defined for body]
def PrefixFree (C : Code σ) : Prop :=
  ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁.IsPrefix w₂ → w₁ = w₂

@[well_defined for body]
def kraftSum (σ : Type*) [Fintype σ] (ls : List ℕ) : ℚ :=
  (ls.map (fun l => (1 : ℚ) / (Fintype.card σ : ℚ) ^ l)).sum

@[well_defined for body]
def stringsOfLength (n : ℕ) :
    Finset (List σ) :=
  Finset.univ.image (fun f : Fin n → σ => List.ofFn f)

@[well_defined for body]
def extensions (w : List σ) (n : ℕ) : Finset (List σ) :=
  (stringsOfLength n).filter (fun v => w.IsPrefix v)

@[well_defined for body]
def blocked (C : Code σ) (w : List σ) : Prop :=
  (∃ c ∈ C, c.IsPrefix w) ∨ (∃ c ∈ C, w.IsPrefix c)

instance blockedDecidable (C : Code σ) (w : List σ) : Decidable (blocked C w) :=
  inferInstanceAs (Decidable (_ ∨ _))

end Kraft

end Background

section Main

universe u

namespace Kraft

variable {σ : Type u} [Fintype σ] [DecidableEq σ] [Nonempty σ]

@[AMS 68]
theorem kraft (ls : List ℕ) (hkraft : kraftSum σ ls ≤ 1) :
    ∃ C : Code σ, PrefixFree C ∧
      C.val.map List.length = (ls : Multiset ℕ) := by sorry

#well_defined_obligations kraft
prove_well_defined kraft by
  wd_unfold
  simp [Fintype.card_ne_zero]

end Kraft

end Main
