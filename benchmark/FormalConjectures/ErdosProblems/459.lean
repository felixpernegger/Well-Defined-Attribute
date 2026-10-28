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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/459.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 459

*References:*
- [erdosproblems.com/459](https://www.erdosproblems.com/459)
- [ErGr80] P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number
  theory*, Monographies de L'Enseignement Mathématique 28 (1980), p.91.
- [OEIS A289280](https://oeis.org/A289280)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/459.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos459

/--
The function from the problem, in its equivalent form: `f u` is the smallest `v > u` all of whose
prime factors divide `u`. (Equivalently, `f u` is the largest `v` such that no `m ∈ (u, v)` is
composed entirely of primes dividing `u * v`.)
-/
@[well_defined if [∀ (v : ℕ), u < v → v ≠ (0 : ℕ),
    ∀ (v : ℕ), u < v → u ≠ (0 : ℕ),
    Set.Nonempty (α := ℕ) {v : ℕ | u < v ∧ v.primeFactors ⊆ u.primeFactors},
    BddBelow (α := ℕ) {v : ℕ | u < v ∧ v.primeFactors ⊆ u.primeFactors}]
  by all_goals try wd_conds]
noncomputable def f (u : ℕ) : ℕ := sInf {v | u < v ∧ v.primeFactors ⊆ u.primeFactors}

/--
Let $f(u)$ be the largest $v$ such that no $m\in (u,v)$ is composed entirely of primes dividing
$uv$. Estimate $f(u)$.

The estimate $u + 2 \le f(u) \le u^2$ holds for every $u \ge 2$. The upper bound is attained
when $u$ is prime, and the lower bound when $u = 2^k - 2$ with $k \ge 2$; Cambie further showed
that $f(n) = (1 + o(1))n$ for almost all $n$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/Woett/Lean-files/blob/main/ErdosProblem459.lean"]
theorem erdos_459 {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u ∧ f u ≤ u ^ 2 := by
  sorry

#well_defined_obligations erdos_459
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | omega
    | exact ⟨u ^ 2, by nlinarith, by rw [Nat.primeFactors_pow _ two_ne_zero]⟩
  ] erdos_459

/--
The upper bound $f u ≤ u ^ 2$ is attained exactly when `u` is prime: $f p = p ^ 2$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/Woett/Lean-files/blob/main/ErdosProblem459.lean"]
theorem erdos_459.variants.upper_tight {p : ℕ} (hp : p.Prime) : f p = p ^ 2 := by
  sorry

#well_defined_obligations erdos_459.variants.upper_tight
attribute [well_defined by
  all_goals first
    | exact OrderBot.bddBelow _
    | exact fun _ _ => hp.ne_zero
    | exact fun _ h => by omega
    | exact ⟨p ^ 2, by nlinarith [hp.two_le], by rw [Nat.primeFactors_pow _ two_ne_zero]⟩
  ] erdos_459.variants.upper_tight

end Erdos459
