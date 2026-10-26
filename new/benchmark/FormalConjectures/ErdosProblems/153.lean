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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/153.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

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
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Pointwise
open Filter Finset Nat

namespace Erdos153

/-- Define $f(n)$ to be the minimum of
$\frac{1}{t}\sum_{1\leq i<t}(s_{i+1}-s_i)^2$ as $A$ ranges over all Sidon sets of size $n$, where
$A+A=\{s_1<\cdots<s_t\}$. -/
-- port: some conditions below did not re-elaborate in the old design; check them.
@[well_defined if [∀ (A : (↑{A : Finset ℕ | #A = n ∧ IsSidon (↑A : Set ℕ)} : Type)) (x : (↑(Set.Ico (1 : ℕ) #((↑A : Finset ℕ) + (↑A : Finset ℕ))) : Type)), Membership.mem (γ := Finset (↑(Set.Ico (1 : ℕ) #((↑A : Finset ℕ) + (↑A : Finset ℕ))) : Type)) univ x → (1 : ℕ) ≤ (↑x : ℕ),
    ∀ (A : (↑{A : Finset ℕ | #A = n ∧ IsSidon (↑A : Set ℕ)} : Type)), (↑(#((↑A : Finset ℕ) + (↑A : Finset ℕ))) : ℝ) ≠ (0 : ℝ),
    Nonempty (↑{A : Finset ℕ | #A = n ∧ IsSidon (↑A : Set ℕ)} : Type),
    BddBelow (α := ℝ) (Set.range fun (A : (↑{A : Finset ℕ | #A = n ∧ IsSidon (↑A : Set ℕ)} : Type)) ↦ have s : Fin #((↑A : Finset ℕ) + (↑A : Finset ℕ)) ≃o ↥((↑A : Finset ℕ) + (↑A : Finset ℕ)) := ((↑A : Finset ℕ) + (↑A : Finset ℕ)).orderIsoOfFin ⋯; HDiv.hDiv (α := ℝ) (∑ i : (↑(Set.Ico (1 : ℕ) #((↑A : Finset ℕ) + (↑A : Finset ℕ))) : Type), HSub.hSub (α := ℝ) (↑(↑((s : Fin #((↑A : Finset ℕ) + (↑A : Finset ℕ)) → ↥((↑A : Finset ℕ) + (↑A : Finset ℕ))) (⟨(↑i : ℕ), ⋯⟩ : Fin #((↑A : Finset ℕ) + (↑A : Finset ℕ)))) : ℕ) : ℝ) (↑(↑((s : Fin #((↑A : Finset ℕ) + (↑A : Finset ℕ)) → ↥((↑A : Finset ℕ) + (↑A : Finset ℕ))) (⟨(↑i : ℕ) - (1 : ℕ), ⋯⟩ : Fin #((↑A : Finset ℕ) + (↑A : Finset ℕ)))) : ℕ) : ℝ) ^ (2 : ℕ)) (↑(#((↑A : Finset ℕ) + (↑A : Finset ℕ))) : ℝ))]
  by all_goals try wd_conds]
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
attribute [well_defined] erdos_153

end Erdos153
