/-
Copyright 2026 The Formal Conjectures Authors.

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
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/153.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 153

#TODO: Formalize the corresponding conjecture for infinite Sidon sets.

*References:*
 - [erdosproblems.com/153](https://www.erdosproblems.com/153)
 - [ESS94] Erdős, P. and Sárközy, A. and Sós, T., On Sum Sets of Sidon Sets, I. Journal of Number
    Theory (1994), 329-347.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/153.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Pointwise
open Filter Finset Nat

namespace Erdos153

/-- Define $f(n)$ to be the minimum of
$\frac{1}{t}\sum_{1\leq i<t}(s_{i+1}-s_i)^2$ as $A$ ranges over all Sidon sets of size $n$, where
$A+A=\{s_1<\cdots<s_t\}$. -/
-- port: the dumped conditions did not elaborate (elided proofs `⋯`); replaced by `n ≠ 0` (for
-- `n = 0`, `A = ∅` and the division is by `#(∅ + ∅) = 0`) and the nonemptiness of the index
-- type; `BddBelow` (the values are `≥ 0`) and the `Fin` bounds are proved below.
@[well_defined if [n ≠ 0, Nonempty (↑{A : Finset ℕ | #A = n ∧ IsSidon (↑A : Set ℕ)} : Type)]
  by all_goals try first
    | wd_conds
    | (have hA : (A.1).Nonempty := Finset.card_ne_zero.1 (A.2.1.symm ▸ h_wd_1)
       exact_mod_cast (hA.add hA).card_pos.ne')
    | exact ⟨0, by rintro _ ⟨A, rfl⟩; dsimp only; positivity⟩]
noncomputable def f (n : ℕ) : ℝ := ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)},
  let s := (A.1 + A).orderIsoOfFin rfl
  (∑ i : Set.Ico 1 ((A.1 + A).card), (s ⟨i, i.2.2⟩ - s ⟨i - 1, by grind⟩) ^ 2 : ℝ) / ((A.1 + A).card : ℝ)

/-- Let $A$ be a finite Sidon set and $A+A=\{s_1<\cdots<s_t\}$. Is it true that
$$\frac{1}{t}\sum_{1\leq i<t}(s_{i+1}-s_i)^2 \to \infty$$
as $\lvert A\rvert\to \infty$? -/
@[category research open, AMS 5]
theorem erdos_153 : answer(sorry) ↔ Tendsto f atTop atTop := by
  sorry

#well_defined_obligations erdos_153
attribute [well_defined by all_goals try wd_eventually] erdos_153

end Erdos153
