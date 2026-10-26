/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/CondorcetJury.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `CondorcetJury`

Mirrored from `LiveLeanTriathlonSorry/CondorcetJury/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Real PMF BigOperators ENNReal NNReal Finset
noncomputable section

open scoped Classical

section Finset

universe u v

end Finset

section Binomial

@[well_defined]
def PMF.apply_NNReal {α : Type} (p : PMF α) (a : α) : NNReal :=
  ENNReal.toNNReal (p a)

-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff {α : Type} (p : PMF α) (a : α) : p.apply_NNReal a if [] := by
-- |   intros; wd_unfold; simpa using PMF.apply_ne_top _ _

end Binomial

section Definitions

@[well_defined]
def jury_majority_decision_probability (p : NNReal) (hp : p ≤ 1) (n : ℕ) : NNReal :=
  ((PMF.binomial p hp (2 * n + 1)).map (fun k => if k > n then true else false)).apply_NNReal true

end Definitions

section MainTheorem

@[well_defined if [p ≤ (1 : NNReal),
    (1 : NNReal) - p ≤ p]
  by all_goals try wd_conds]
def condorcet_extra (p : NNReal) (n : ℕ) : NNReal :=
  ((2 * n + 1).choose n : ℕ) * (p * (1 - p))^(n+1) * (p - (1 - p))

@[well_defined if [p ≤ (1 : NNReal)]
  by all_goals try wd_conds]
def B_term (p : NNReal) (n : ℕ) : NNReal :=
  ((2 * n + 1).choose n : ℕ) * p^n * (1 - p)^(n + 1)

@[well_defined if [p ≤ (1 : NNReal)]
  by all_goals try wd_conds]
def B_term_succ (p : NNReal) (n : ℕ) : NNReal :=
  ((2 * n + 1).choose n : ℕ) * p^(n + 1) * (1 - p)^n

@[AMS 60]
theorem condorcet_jury_theorem (p : NNReal) (hp : p ≤ 1) (hp' : 1/2 < p) (hp_lt : p < 1)
    (n m : ℕ) (n_lt_m : n < m) :
    jury_majority_decision_probability p hp n < jury_majority_decision_probability p hp m := by sorry

#well_defined_obligations condorcet_jury_theorem
attribute [well_defined] condorcet_jury_theorem

end MainTheorem

end

end Main
