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
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/379.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 379

*Reference:* [erdosproblems.com/379](https://www.erdosproblems.com/379)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/379.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos379

open Filter

@[well_defined if [Set.Nonempty (α := ℕ) {s : ℕ | ∀ k ∈ Finset.Ico (1 : ℕ) n, ∃ (p : ℕ), Nat.Prime p ∧ p ^ s ∣ n.choose k},
    BddAbove (α := ℕ) {s : ℕ | ∀ k ∈ Finset.Ico (1 : ℕ) n, ∃ (p : ℕ), Nat.Prime p ∧ p ^ s ∣ n.choose k}]
  by all_goals try wd_conds]
noncomputable def S (n : ℕ) : ℕ :=
  sSup {s | ∀ k ∈ Finset.Ico 1 n, ∃ p, p.Prime ∧ p^s ∣n.choose k}

/--
Let $S(n)$ denote the largest integer such that, for all $1 ≤ k < n$, the binomial coefficient
$\binom{n}{k}$ is divisible by $p^S(n)$ for some prime $p$ (depending on $k$).Then
$\limsup S(n) = \infty$.

This was formalized in Lean by Tao.
-/
@[category research solved, AMS 11,
formal_proof using lean4 at "https://github.com/teorth/analysis/blob/4f623b0f4cacdb967f1f8132db0becaee0f1fb3d/Analysis/Misc/erdos_379.lean#L90",
formal_proof using formal_conjectures at "https://github.com/XC0R/formal-conjectures/blob/80a965e9a85d3f3dabd0a398a49adab6742ea6e0/FormalConjectures/ErdosProblems/379.lean#L123"]
theorem erdos_379 : atTop.limsup (fun n => (S n : ℕ∞)) = ⊤ := by
  sorry

#well_defined_obligations erdos_379
attribute [well_defined by all_goals try wd_eventually] erdos_379

end Erdos379
