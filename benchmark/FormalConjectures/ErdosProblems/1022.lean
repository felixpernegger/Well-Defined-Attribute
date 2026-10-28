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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1022.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1022

*References:*
- [erdosproblems.com/1022](https://www.erdosproblems.com/1022)
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [Lo68] Lovász, L., *On covering of graphs*. Theory of Graphs (Proc. Colloq., Tihany, 1966)
  (1968), 231-236.
- [Wo13b] Wood, D. R., *Hypergraph colouring and degeneracy*. arXiv:1310.2972 (2013).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1022.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos1022

/-- `SparseImpliesPropertyB t c` asserts that every finite family `F` of finite sets, all of
size at least `t`, such that for every nonempty finite set `X` there are `< c * |X|` many
`A ∈ F` with `A ⊆ X`, has property B. -/
@[well_defined]
def SparseImpliesPropertyB (t : ℕ) (c : ℝ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, t ≤ A.card) →
    (∀ X : Finset ℕ, X.Nonempty → ((F.filter (· ⊆ X)).card : ℝ) < c * (X.card : ℝ)) →
    F.HasPropertyB

/--
Is there a constant $c_t$, where $c_t\to \infty$ as $t\to \infty$, such that if $\mathcal{F}$
is a finite family of finite sets, all of size at least $t$, and for every set $X$ there are
$<c_t\lvert X\rvert$ many $A\in \mathcal{F}$ with $A\subseteq X$, then $\mathcal{F}$ has
chromatic number $2$ (in other words, has property B)?

This is false, and $c_t<2$ for all $t$: a counterexample is provided by Wood [Wo13b], who
constructs, for any $r\geq 2$, a triangle-free $2$-degenerate $r$-uniform hypergraph with
chromatic number $3$. A similar counterexample was found independently by KoishiChan in the
comments.

This was formalized in Lean by Alexeev using Aristotle.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
"https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos1022.lean"]
theorem erdos_1022 : answer(False) ↔
    ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop Filter.atTop ∧
      ∀ t : ℕ, SparseImpliesPropertyB t (c t) := by
  sorry

#well_defined_obligations erdos_1022
attribute [well_defined by all_goals try wd_eventually] erdos_1022

/--
This is false, and $c_t<2$ for all $t$: a counterexample is provided by Wood [Wo13b], who
constructs, for any $r\geq 2$, a triangle-free $2$-degenerate $r$-uniform hypergraph with
chromatic number $3$. A similar counterexample was found independently by KoishiChan in the
comments.
-/
@[category research solved, AMS 5]
theorem erdos_1022.variants.lt_two : answer(True) ↔
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 := by
  sorry

#well_defined_obligations erdos_1022.variants.lt_two
attribute [well_defined] erdos_1022.variants.lt_two

/--
Erdős originally conjectured, in this language, that $c_2=1$, which he reports in [Er71] was
proved by Lovász.
-/
@[category research solved, AMS 5]
theorem erdos_1022.variants.lovasz :
    IsGreatest {c : ℝ | SparseImpliesPropertyB 2 c} 1 := by
  sorry

#well_defined_obligations erdos_1022.variants.lovasz
attribute [well_defined] erdos_1022.variants.lovasz

end Erdos1022
