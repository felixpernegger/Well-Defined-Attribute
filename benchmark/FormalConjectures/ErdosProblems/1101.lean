/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1101.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1101

*Reference:* [erdosproblems.com/1101](https://www.erdosproblems.com/1101)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1101.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Filter

namespace Erdos1101

/-- The set of integers not divisible by any u_i. -/
@[well_defined]
def ASet (u : ℕ → ℕ) : Set ℕ :=
  { a | ∀ i, ¬ u i ∣ a }

/-- The sequence of integers A_u which are not divisible by any u_i
arranged in a monotonic sequence. -/
@[well_defined if [(↑n : ℕ∞) < Set.encard (α := ℕ) {a : ℕ | a ∈ Erdos1101.ASet u}]
  by all_goals try wd_conds]
noncomputable def A (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.nth (fun a => a ∈ ASet u) n

/-- t_x such that u_0 ... u_{t_x-1} ≤ x < u_0 ... u_{t_x}.
-/
@[well_defined if [Set.Nonempty (α := ℕ) {k : ℕ | ∏ i ∈ Finset.range k, u i ≤ x},
    BddAbove (α := ℕ) {k : ℕ | ∏ i ∈ Finset.range k, u i ≤ x}]
  by all_goals try wd_conds]
noncomputable def t (u : ℕ → ℕ) (x : ℕ) : ℕ :=
  sSup { k | ∏ i ∈ Finset.range k, u i ≤ x }

/-- A sequence is "good" if
1. it is strictly monotone
2. it is pairwise coprime
3. the sum of reciprocals converges
4. the gap between consecutive elements in A(u) is bounded relative to t_x. -/
@[well_defined if [StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → ∀ (n : ℕ), (↑(u n) : ℝ) ≠ (0 : ℝ),
    StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → (Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(u n) : ℝ)) → ∀ ε > (0 : ℝ), ∀ (x k : ℕ), well_defined% (Erdos1101.A u k),
    StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → (Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(u n) : ℝ)) → ∀ ε > (0 : ℝ), ∀ (x k : ℕ), Erdos1101.A u k < x → well_defined% (Erdos1101.A u (k + (1 : ℕ))),
    StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → (Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(u n) : ℝ)) → ∀ ε > (0 : ℝ), ∀ (x k : ℕ), Erdos1101.A u k < x → well_defined% (Erdos1101.A u k),
    StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → (Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(u n) : ℝ)) → ∀ ε > (0 : ℝ), ∀ (x k : ℕ), Erdos1101.A u k < x → well_defined% (Erdos1101.t u x),
    StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → (Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(u n) : ℝ)) → ∀ ε > (0 : ℝ), ∀ (x k : ℕ), Erdos1101.A u k < x → ∀ (i : ℕ), (↑(u i) : ℝ) ≠ (0 : ℝ),
    StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → (Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(u n) : ℝ)) → ∀ ε > (0 : ℝ), ∀ (x k : ℕ), Erdos1101.A u k < x → Multipliable (α := ℝ) fun (i : ℕ) ↦ (1 : ℝ) - (1 : ℝ) / (↑(u i) : ℝ),
    StrictMono u → (∀ (i j : ℕ), i ≠ j → (u i).Coprime (u j)) → (Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / (↑(u n) : ℝ)) → ∀ ε > (0 : ℝ), ∀ (x k : ℕ), Erdos1101.A u k < x → ∏' (i : ℕ), ((1 : ℝ) - (1 : ℝ) / (↑(u i) : ℝ)) ≠ (0 : ℝ)]
  by
    all_goals try wd_eventually
    wd_pointwise
    all_goals try first | wd_conds | exact h_wd_2 ‹_› ‹_› ‹_› ε ‹_› x k]
def IsGood (u : ℕ → ℕ) : Prop :=
  StrictMono u ∧
  (∀ i j, i ≠ j → Coprime (u i) (u j)) ∧
  Summable (fun n => 1 / (u n : ℝ)) ∧
  ∀ ε > 0, ∀ᶠ x in atTop,
    ∀ k, A u k < x →
      (A u (k + 1) : ℝ) - A u k < (1 + ε) * (t u x : ℝ) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹

/-- 1. There is NO good sequence with polynomial growth. -/
@[category research open, AMS 11]
theorem erdos_1101.parts.i :
    ¬ ∃ u, IsGood u ∧ ∃ k : ℕ, (fun n => (u n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ k) := by
  sorry

#well_defined_obligations erdos_1101.parts.i
attribute [well_defined by all_goals try wd_eventually] erdos_1101.parts.i

/-- 2. There is a good sequence with sub-exponential growth. -/
@[category research open, AMS 11]
theorem erdos_1101.parts.ii :
    ∃ u, IsGood u ∧ (fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
  sorry

#well_defined_obligations erdos_1101.parts.ii
attribute [well_defined by all_goals try wd_eventually] erdos_1101.parts.ii

end Erdos1101
