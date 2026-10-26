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
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/Kraft.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `Kraft`

Mirrored from `LiveLeanTriathlonSorry/Kraft/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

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

-- port: some conditions below did not re-elaborate in the old design; check them.
@[well_defined if [WellDefinedDump.wdOf.{u_1 + 1} (α := Finset (List σ)) (Kraft.stringsOfLength n)]
  by all_goals try wd_conds]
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
