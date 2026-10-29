/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/SinkhornTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `SinkhornTheorem`

Mirrored from `LiveLeanTriathlonSorry/SinkhornTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Background

open Matrix Filter Topology

@[well_defined]
abbrev RVec (N : ℕ) := Fin N → ℝ

@[well_defined]
abbrev RSMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

variable {N : ℕ}

-- ported: recursive, so explicit conditions instead of `for body`, certified below.
noncomputable def RCseq (A : RSMatrix N) (n : ℕ) : (RVec N × RVec N) :=
  match n with
  | 0 => (1, (1 ᵥ* A)⁻¹)
  | n + 1 =>
    let (d, e) := RCseq A n;
    let A' := (diagonal d) * A * (diagonal e);
    let d' := (A' *ᵥ 1)⁻¹;
    let e' := (1 ᵥ* ((diagonal d') * A'))⁻¹;
    (d' * d, e * e')

#well_defined_obligations RCseq
attribute [well_defined if ∀ i j, 0 < A i j by
  · -- A column sum of a positive matrix.
    rename_i a
    refine ne_of_gt ?_
    simp only [vecMul, dotProduct, Pi.one_apply, one_mul]
    exact Finset.sum_pos (fun i _ => h_wd i a) ⟨a, Finset.mem_univ _⟩
  -- sorry: by induction on `n` the scalings `d`, `e` stay positive, so the row and column sums of
  -- the positive matrices `diagonal d * A * diagonal e` (and its rescaling) are positive.
  all_goals sorry
  ] RCseq

@[well_defined _ _ x3 if [∀ (i j : Fin N), (0 : ℝ) < A i j]
  by all_goals try wd_conds]
noncomputable def RCseqLeft (A : RSMatrix N) (n : ℕ) : RVec N := (RCseq A n).1

@[well_defined _ _ x3 if [∀ (i j : Fin N), (0 : ℝ) < A i j]
  by all_goals try wd_conds]
noncomputable def RCseqRight (A : RSMatrix N) (n : ℕ) : RVec N := (RCseq A n).2

@[well_defined if [∀ (a : Fin N), well_defined% (RCseqLeft A n a),
    ∀ (a : Fin N), well_defined% (RCseqRight A n a)]
  by all_goals try wd_conds]
noncomputable def colOneSeq (A : RSMatrix N) (n : ℕ) : RSMatrix N :=
  (diagonal (RCseqLeft A n)) * A * (diagonal (RCseqRight A n))

@[well_defined if [∀ (a : Fin N), well_defined% (RCseqLeft A (n + (1 : ℕ)) a),
    ∀ (a : Fin N), well_defined% (RCseqRight A n a)]
  by all_goals try wd_conds]
noncomputable def rowOneSeq (A : RSMatrix N) (n : ℕ) : RSMatrix N :=
  (diagonal (RCseqLeft A (n + 1))) * A * (diagonal (RCseqRight A n))

@[well_defined _ _ x3 if [well_defined% (colOneSeq A n)]
  by all_goals try wd_conds]
noncomputable def rowSums (A : RSMatrix N) (n : ℕ) : RVec N := colOneSeq A n *ᵥ 1

@[well_defined _ _ x3 if [well_defined% (rowOneSeq A n)]
  by all_goals try wd_conds]
noncomputable def colSums (A : RSMatrix N) (n : ℕ) : RVec N := 1 ᵥ* rowOneSeq A n

end Background

section Main

open Matrix Finset Filter Topology

@[AMS 15]
theorem sinkhorn_uniqueness {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (d₁ d₂ d₁' d₂' : Fin n → ℝ)
    (hd₁ : ∀ i, 0 < d₁ i)
    (hd₂ : ∀ i, 0 < d₂ i)
    (hd₁' : ∀ i, 0 < d₁' i)
    (hd₂' : ∀ i, 0 < d₂' i)
    (hDS : diagonal d₁ * A * diagonal d₂ ∈ doublyStochastic ℝ (Fin n))
    (hDS' : diagonal d₁' * A * diagonal d₂' ∈ doublyStochastic ℝ (Fin n)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ i, d₁' i = c * d₁ i) ∧
      (∀ i, d₂' i = d₂ i / c) := by sorry

#well_defined_obligations sinkhorn_uniqueness
attribute [well_defined] sinkhorn_uniqueness

end Main
