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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/648.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 648

*References:*
- [erdosproblems.com/648](https://www.erdosproblems.com/648)
- [Er95c] Erdős, Paul, *Some problems in number theory*. Octogon Math. Mag. (1995), 3-5.
- [Ca25b] S. Cambie, *On Erdős problem #648*. arXiv:2503.22691 (2025).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/648.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Asymptotics

namespace Erdos648

/-
Divergences from the hosted theorems (details in statements/648/draft.json):
- the sequence range follows the problem text, `2 ≤ a_1 < ⋯ < a_t < n` (`Set.Ico 2 n`);
  both hosted theorems allow `0 < m ≤ n` (`Set.Ioc 0 n`), which admits `1` and `n`.
- `P` is the FC-house `Nat.maxPrimeFac`; the hosted files define
  `P n = (n.primeFactors.max).getD 1`. The two agree on `2 ≤ m`.
- the sequence is a strictly monotone `a : Fin t → ℕ` (FC house shape); the hosted
  theorems use a `List ℕ` with `IsChain`.
-/

/--
`g n` is the largest `t` such that there exist integers `2 ≤ a 0 < a 1 < ⋯ < a (t - 1) < n`
whose greatest prime factors are strictly decreasing. -/
@[well_defined if [∀ (t : ℕ) (a : Fin t → ℕ), StrictMono a → (∀ (i : Fin t), a i ∈ Set.Ico (2 : ℕ) n) → ∀ (i : Fin t), (1 : ℕ) < a i,
    Set.Nonempty (α := ℕ) {t : ℕ | ∃ (a : Fin t → ℕ), StrictMono a ∧ (∀ (i : Fin t), a i ∈ Set.Ico (2 : ℕ) n) ∧ StrictAnti (β := ℕ) fun (i : Fin t) ↦ (a i).maxPrimeFac},
    BddAbove (α := ℕ) {t : ℕ | ∃ (a : Fin t → ℕ), StrictMono a ∧ (∀ (i : Fin t), a i ∈ Set.Ico (2 : ℕ) n) ∧ StrictAnti (β := ℕ) fun (i : Fin t) ↦ (a i).maxPrimeFac}]
  by all_goals try wd_conds]
noncomputable def g (n : ℕ) : ℕ :=
  sSup {t | ∃ a : Fin t → ℕ, StrictMono a ∧ (∀ i, a i ∈ Set.Ico 2 n) ∧
    StrictAnti fun i => (a i).maxPrimeFac}

/--
Let $g(n)$ denote the largest $t$ such that there exist integers $2\leq a_1<a_2<\cdots <a_t <n$
such that $$P(a_1)>P(a_2)>\cdots >P(a_t)$$ where $P(m)$ is the greatest prime factor of $m$.
Estimate $g(n)$.

Stijn Cambie has proved [Ca25b] $$g(n) \asymp \left(\frac{n}{\log n}\right)^{1/2}.$$
Cambie further asks whether there exists a constant $c$ such that
$$g(n) \sim c \left(\frac{n}{\log n}\right)^{1/2}.$$
Cambie's proof shows that such a $c$ must satisfy $2\leq c\leq 2\sqrt{2}$.

The sequence $a_1<a_2<\cdots<a_t$ is packaged as a strictly monotone map `a : Fin t → ℕ`
with $2\leq a_i<n$, the greatest prime factor $P$ is `Nat.maxPrimeFac`, and $g(n)$ is the
supremum in `ℕ` of the achievable lengths $t$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/68da20b96673899166e94638f5a7fffeb7231d35/src/latest/ErdosProblems/Erdos648.lean"]
theorem erdos_648 :
    (fun n => (g n : ℝ)) =Θ[atTop] fun n => Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
  sorry

#well_defined_obligations erdos_648
attribute [well_defined by all_goals try wd_eventually] erdos_648

end Erdos648
