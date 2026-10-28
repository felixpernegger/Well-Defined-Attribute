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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/796.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 796

*Reference:* [erdosproblems.com/796](https://www.erdosproblems.com/796)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/796.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos796

open Filter
open scoped Topology

/-- The number of unordered representations `m = a₁ * a₂` by two distinct
elements `a₁ < a₂` of `A`. -/
@[well_defined]
def repCount (A : Finset ℕ) (m : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun a => a.1 < a.2 ∧ a.1 * a.2 = m).card

/-- `A` has at most `k - 1` representations of every `m` (fewer than `k`). -/
@[well_defined if [∀ (m : ℕ), well_defined% (Erdos796.repCount A m)]
  by all_goals try wd_conds]
def HasRepBound (k : ℕ) (A : Finset ℕ) : Prop := ∀ m : ℕ, repCount A m < k

open scoped Classical in
/-- `g k n = g_k(n)` is the largest size of a subset `A ⊆ {1, …, n}` in which
every `m` has fewer than `k` representations `m = a₁ a₂` with `a₁ < a₂ ∈ A`. -/
@[well_defined if [∀ x ∈ (Finset.Icc (1 : ℕ) n).powerset, well_defined% (Erdos796.HasRepBound k x)]
  by all_goals try wd_conds]
noncomputable def g (k n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (HasRepBound k)).sup Finset.card

/-- The proposed second-order rescaling of `g_3(n)`:
`(g_3(n) - (log log n / log n) · n) / (n / log n)`, whose limit is the constant
`c` in the problem. -/
@[well_defined if [well_defined% (Erdos796.g (3 : ℕ) n),
    (0 : ℝ) < (↑n : ℝ),
    (0 : ℝ) < Real.log (↑n : ℝ),
    Real.log (↑n : ℝ) ≠ (0 : ℝ),
    (↑n : ℝ) / Real.log (↑n : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def normalizedError (n : ℕ) : ℝ :=
  ((g 3 n : ℝ) - (n : ℝ) * Real.log (Real.log n) / Real.log n) / ((n : ℝ) / Real.log n)

/--
Let $k\geq 2$ and let $g_k(n)$ be the largest possible size of
$A\subseteq \{1,\ldots,n\}$ such that every $m$ has $<k$ solutions to
$m=a_1a_2$ with $a_1<a_2\in A$. Is it true that
$$g_3(n)=\frac{\log\log n}{\log n}n+(c+o(1))\frac{n}{\log n}$$
for some constant $c$?

The answer is yes: the rescaled error `normalizedError` converges.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-796/Research/CanonicalTail.lean"]
theorem erdos_796 :
    answer(True) ↔ ∃ c : ℝ, Tendsto normalizedError atTop (𝓝 c) := by
  sorry

#well_defined_obligations erdos_796
attribute [well_defined by all_goals try wd_eventually] erdos_796

end Erdos796
