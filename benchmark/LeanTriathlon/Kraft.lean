/-
Copyright (c) 2026 Krsto Proroković. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Krsto Proroković and Numina Team
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Attr.Register
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/Kraft.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `Kraft`

Mirrored from `LiveLeanTriathlonSorry/Kraft/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Background

open scoped BigOperators

universe u

namespace Kraft

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

@[well_defined]
abbrev Code (σ : Type*) := Finset (List σ)

@[well_defined]
def PrefixFree (C : Code σ) : Prop :=
  ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁.IsPrefix w₂ → w₁ = w₂

@[well_defined if [∀ (l : ℕ), HPow.hPow (α := ℚ) (↑(Fintype.card σ) : ℚ) l ≠ (0 : ℚ)]
  by all_goals try wd_conds]
def kraftSum (σ : Type*) [Fintype σ] (ls : List ℕ) : ℚ :=
  (ls.map (fun l => (1 : ℚ) / (Fintype.card σ : ℚ) ^ l)).sum

@[well_defined]
def stringsOfLength (n : ℕ) :
    Finset (List σ) :=
  Finset.univ.image (fun f : Fin n → σ => List.ofFn f)

-- port: the dumped condition was `stringsOfLength n` being well defined, which has no
-- conditions (`@[well_defined]`), so there is none.
@[well_defined]
def extensions (w : List σ) (n : ℕ) : Finset (List σ) :=
  (stringsOfLength n).filter (fun v => w.IsPrefix v)

@[well_defined]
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
attribute [well_defined by
  simp [Fintype.card_ne_zero]
  ] kraft

end Kraft

end Main
