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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/889.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 889

*Reference:* [erdosproblems.com/889](https://www.erdosproblems.com/889)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/889.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Finset Nat Filter Topology

namespace Erdos889

/--
$v(n,k)$ counts the prime factors of $n+k$ which do not divide $n+i$
for all $0 \le i < k$.
-/
@[well_defined if [n + k ≠ (0 : ℕ),
    ∀ (x : ℕ), n + k ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def v (n k : ℕ) : ℕ :=
  ((n + k).primeFactors.filter (fun p =>
    ∀ i ∈ range k, ¬ p ∣ n + i)).card

/--
$v_0(n)$ is the supremum of $v(n,k)$ for all $k \ge 0$.
-/
@[well_defined if [∀ (k : ℕ), well_defined% (Erdos889.v n k)]
  by all_goals try wd_conds]
noncomputable def v₀ (n : ℕ) : ℕ∞ :=
  ⨆ k, (v n k : ℕ∞)

/--
Let $v(n,k)$ count the prime factors of $n+k$ which
do not divide $n+i$ for $0\leq i < k$. Is it true that
$v_0(n)=\max_{k\geq 0}v(n,k)\to \infty$ as $n\to \infty$?
-/
@[category research open, AMS 11]
theorem erdos_889 : Tendsto v₀ atTop (𝓝 ⊤) := by
  sorry

#well_defined_obligations erdos_889
attribute [well_defined by all_goals try wd_eventually] erdos_889

/--
$v_0(n) > 1$ for all $n$ except $n$ = 0, 1, 2, 3, 4, 7, 8, 16

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
@[category research solved, AMS 11]
theorem erdos_889.variants.v0_gt_1 :
    ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n := by
  sorry

#well_defined_obligations erdos_889.variants.v0_gt_1
attribute [well_defined] erdos_889.variants.v0_gt_1

/--
$v_l(n)$ is the supremum of $v(n,k)$ for all $k \ge l$
-/
@[well_defined if [∀ k ≥ l, well_defined% (Erdos889.v n k)]
  by all_goals try wd_conds]
noncomputable def v_l (l n : ℕ) : ℕ∞ :=
  ⨆ k ≥ l, (v n k : ℕ∞)

/--
Let $v_l(n) = \max_{k\geq l} v(n,k)$. For every fixed $l$,
$v_l(n) \to \infty$ as $n \to \infty$

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
@[category research open, AMS 11]
theorem erdos_889.variants.general :
    ∀ l, Tendsto (v_l l) atTop (𝓝 ⊤) := by
  sorry

#well_defined_obligations erdos_889.variants.general
attribute [well_defined by all_goals try wd_eventually] erdos_889.variants.general

/--
Does $v_1(n) = 1$ have finite solutions?

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
@[category research open, AMS 11]
theorem erdos_889.variants.v1_eq_1_finite :
    answer(sorry) ↔ {n | v_l 1 n = 1}.Finite := by
  sorry

#well_defined_obligations erdos_889.variants.v1_eq_1_finite
attribute [well_defined] erdos_889.variants.v1_eq_1_finite

/--
$V(n,k)$ is the number of primes $p$ such that
$p^\alpha$ exactly divides $n+k$ and
for all $0 \le i < k$, $p^\alpha$ does not divide $n+i$,
where $\alpha$ is the multiplicity of $p$ in the factorization of $n+k$.
-/
@[well_defined if [n + k ≠ (0 : ℕ),
    ∀ (x : ℕ), n + k ≠ (0 : ℕ),
    ∀ x ∈ (n + k).primeFactors, ∀ i ∈ range k, n + k ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def V (n k : ℕ) : ℕ :=
  ((n + k).primeFactors.filter (fun p =>
    ∀ i ∈ range k, ¬ p ^ ((n + k).factorization p) ∣ n + i)).card

/--
$V_l(n)$ is the supremum of $V(n,k)$ for all $k \ge l$
-/
@[well_defined if [∀ k ≥ l, well_defined% (Erdos889.V n k)]
  by all_goals try wd_conds]
noncomputable def V_l (l n : ℕ) : ℕ∞ :=
  ⨆ k ≥ l, (V n k : ℕ∞)

/--
Does $V_1(n) = 1$ have finite solutions?

This is a modification of `erdos_889.variants.v1_eq_1_finite`,
which might make it more amenable to attack according to [ErSe67].

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
@[category research open, AMS 11]
theorem erdos_889.variants.V1_eq_1_finite :
    answer(sorry) ↔ {n | V_l 1 n = 1}.Finite := by
  sorry

#well_defined_obligations erdos_889.variants.V1_eq_1_finite
attribute [well_defined] erdos_889.variants.V1_eq_1_finite

end Erdos889
