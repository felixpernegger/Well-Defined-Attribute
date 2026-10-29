/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/FreimanTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `FreimanTheorem`

Mirrored from `LiveLeanTriathlonSorry/FreimanTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat Finset Set Pointwise

structure GFLP where
  dim : Nat
  x0 : ℤ
  x : Fin dim → ℤ
  L : Fin dim → ℕ

@[well_defined]
def setOfGFLP (A : GFLP) : Set ℤ :=
  {e | ∃ f : Fin A.dim → ℕ, (∀ i : Fin A.dim, f i < A.L i)
    ∧ e = A.x0 + ∑ i : Fin A.dim, f i * A.x i}
@[well_defined if [(↑A.card : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable
def QuotSum (A : Finset ℤ) : ℝ :=
  (A + A).card / (A.card : ℝ)

@[AMS 11]
theorem Freiman (K : ℝ) : ∃ dim size : ℕ,
    ∀ A : Finset ℤ, QuotSum A ≤ K →
      ∃ L : GFLP,
        ↑A ⊆ setOfGFLP L
        ∧ L.dim ≤ dim
        ∧ (setOfGFLP L).ncard ≤ size * A.card := by sorry

-- refactored: see `Freiman.refactored` (certified) and `Freiman.iff_refactored`.
-- junk, benign: `QuotSum ∅ = 0 / 0 = 0`, so `A = ∅` passes `QuotSum A ≤ K` for `K ≥ 0`; the
-- conclusion still holds there (a progression with some `L i = 0` is empty). The finiteness
-- needed by `ncard` holds: a progression is the image of a finite box.
#well_defined_obligations Freiman
attribute [well_defined by
  all_goals try
    have hbox := Set.Finite.pi (t := fun i => Set.Iio (L.L i)) fun i => Set.finite_Iio _
    refine (hbox.image fun f => L.x0 + ∑ i : Fin L.dim, (f i : ℤ) * L.x i).subset ?_
    rintro e ⟨f, hf, rfl⟩
    exact ⟨f, by simpa using hf, rfl⟩
  ] Freiman


/-- `Freiman` without junk values: `A` is nonempty before `QuotSum A` divides by `|A|`. Equivalent
to `Freiman` (`Freiman.iff_refactored`): for `A = ∅` an empty progression of dimension `1` works. -/
theorem Freiman.refactored (K : ℝ) : ∃ dim size : ℕ,
    ∀ A : Finset ℤ, A.Nonempty → QuotSum A ≤ K →
      ∃ L : GFLP,
        ↑A ⊆ setOfGFLP L
        ∧ L.dim ≤ dim
        ∧ (setOfGFLP L).ncard ≤ size * A.card := by sorry

#well_defined_obligations Freiman.refactored
attribute [well_defined by
  all_goals first
    | (exact Nat.cast_ne_zero.2 (Finset.card_pos.2 ‹_›).ne')
    | (have hbox := Set.Finite.pi (t := fun i => Set.Iio (L.L i)) fun i => Set.finite_Iio _
       refine (hbox.image fun f => L.x0 + ∑ i : Fin L.dim, (f i : ℤ) * L.x i).subset ?_
       rintro e ⟨f, hf, rfl⟩
       exact ⟨f, by simpa using hf, rfl⟩)
  ] Freiman.refactored

theorem Freiman.iff_refactored : type_of% Freiman ↔ type_of% Freiman.refactored := by
  constructor
  · intro H K
    obtain ⟨dim, size, h⟩ := H K
    exact ⟨dim, size, fun A _ hK => h A hK⟩
  · intro H K
    obtain ⟨dim, size, h⟩ := H K
    refine ⟨max dim 1, size, fun A hK => ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have hL : setOfGFLP ⟨1, 0, fun _ => 0, fun _ => 0⟩ = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨f, hf, _⟩ => Nat.not_lt_zero _ (hf 0)
      exact ⟨⟨1, 0, fun _ => 0, fun _ => 0⟩, by simp, le_max_right _ _, by simp [hL]⟩
    · obtain ⟨L, h1, h2, h3⟩ := h A hA hK
      exact ⟨L, h1, h2.trans (le_max_left _ _), h3⟩

end Main
