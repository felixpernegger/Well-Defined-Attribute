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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/270.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 270

*References:*
- [erdosproblems.com/270](https://www.erdosproblems.com/270)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [Ha75] Hansen, E. R., *A Table of Series and Products*. Prentice-Hall (1975), 87.
- [CrKo25] T. Crmarić and V. Kovač, *On the irrationality of certain super-polynomially decaying
  series*. arXiv:2504.18712 (2025).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/270.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter

namespace Erdos270

/-- The series $\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}$, indexed from $0$. -/
@[well_defined if [∀ (n : ℕ), ∏ i ∈ Finset.Icc (n + (2 : ℕ)) (n + (1 : ℕ) + f (n + (1 : ℕ))), (↑i : ℝ) ≠ (0 : ℝ),
    Summable (α := ℝ) fun (n : ℕ) ↦ (∏ i ∈ Finset.Icc (n + (2 : ℕ)) (n + (1 : ℕ) + f (n + (1 : ℕ))), (↑i : ℝ))⁻¹]
  by
    all_goals try wd_eventually
    wd_pointwise
    all_goals try wd_conds]
noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

/--
Let $f(n)\to \infty$ as $n\to \infty$. Is it true that
$$\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}$$
is irrational?

Erdős and Graham [ErGr80] write 'the answer is almost surely in the affirmative if $f(n)$ is
assumed to be nondecreasing'. Even the case $f(n)=n$ is unknown, although Hansen [Ha75] has
shown that
$$\sum_n \frac{1}{\binom{2n}{n}}=\sum_n \frac{n!}{(n+1)\cdots (n+n)}=\frac{1}{3}+\frac{2\pi}{3^{5/2}}$$
is transcendental.

Crmarić and Kovač [CrKo25] have shown that the answer to this question is no in a strong sense:
for any $\alpha \in (0,\infty)$ there exists a function $f:\mathbb{N}\to\mathbb{N}$ such that
$f(n)\to \infty$ as $n\to\infty$ and
$$\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}=\alpha.$$
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos270.lean#L1027"]
theorem erdos_270 : answer(False) ↔
    ∀ f : ℕ → ℕ, Tendsto f atTop atTop → Irrational (series f) := by
  sorry

#well_defined_obligations erdos_270
attribute [well_defined by all_goals try wd_eventually] erdos_270

/--
Crmarić and Kovač [CrKo25]: for any $\alpha \in (0,\infty)$ there exists a function
$f:\mathbb{N}\to\mathbb{N}$ such that $f(n)\to \infty$ as $n\to\infty$ and
$$\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}=\alpha.$$
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos270.lean#L1009"]
theorem erdos_270.variants.every_value (α : ℝ) (hα : 0 < α) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      HasSum (fun n : ℕ => (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹) α := by
  sorry

#well_defined_obligations erdos_270.variants.every_value
attribute [well_defined by all_goals try wd_eventually] erdos_270.variants.every_value

/--
It is still possible that this sum is always irrational if $f$ is assumed to be non-decreasing;
Crmarić and Kovač [CrKo25] show that the set of the possible values of such a sum has Lebesgue
measure zero.
-/
@[category research open, AMS 11]
theorem erdos_270.variants.monotone : answer(sorry) ↔
    ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop → Irrational (series f) := by
  sorry

#well_defined_obligations erdos_270.variants.monotone
attribute [well_defined by all_goals try wd_eventually] erdos_270.variants.monotone

/-- Even the case $f(n)=n$ is unknown. -/
@[category research open, AMS 11]
theorem erdos_270.variants.linear : answer(sorry) ↔ Irrational (series id) := by
  sorry

#well_defined_obligations erdos_270.variants.linear
attribute [well_defined by
  wd_pointwise
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  -- port: the product obligation comes twice now.
  all_goals try
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    simp only [Finset.mem_Icc] at hi
    exact_mod_cast (by omega : i ≠ 0)
  -- sorry: the product has `n + 1` factors `≥ 2`, so the terms are at most `1 / 2 ^ (n + 1)`.
  · sorry
  ] erdos_270.variants.linear

end Erdos270
