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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/469.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false


/-!
# Erdős Problem 469

*References:*
- [erdosproblems.com/469](https://www.erdosproblems.com/469)
- [Le25] Lewis, Z. J., *On the convergence of the reciprocal sum of primitive pseudoperfect
  numbers*. Preprint (2025).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/469.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos469

/-- The proposition that `n` is a sum of distinct proper divisors. -/
@[well_defined if [∀ (S : Finset ℕ), n ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def Nat.IsSumDivisors (n : ℕ) : Prop :=
  ∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = n

open Erdos469

/--
Let $A$ be the set of all $n$ such that $n = d_1 + ⋯ + d_k$ with $d_i$ distinct
proper divisors of $n$, but this is not true for any $m ∣ n$ with $m < n$. Does:
$$
  \sum_{n ∈ A} \frac 1 n
$$
converge?

Yes: the sum converges. This was proved by Lewis [Le25], whose proof has been formalized in
Lean.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/68da20b96673899166e94638f5a7fffeb7231d35/src/latest/ErdosProblems/Erdos469.lean"]
theorem erdos_469 :
    letI A := {n : ℕ | 0 < n ∧ n.IsSumDivisors ∧ ∀ m < n, m ∣ n → ¬ m.IsSumDivisors}
    answer(True) ↔ Summable fun n : A ↦ 1 / (n : ℝ) := by
  sorry

#well_defined_obligations erdos_469
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | exact (Nat.pos_of_dvd_of_pos ‹_ ∣ _› ‹0 < _›).ne'
    | exact_mod_cast x.2.1.ne'
  ] erdos_469

end Erdos469
