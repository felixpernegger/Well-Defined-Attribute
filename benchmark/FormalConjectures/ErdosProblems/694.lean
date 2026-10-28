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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/694.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 694

*Reference:* [erdosproblems.com/694](https://www.erdosproblems.com/694)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/694.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos694

open Filter Topology Real

/--
Let $f_\max(n)$ be the largest $m$ such that $\phi(m) = n$, and
$f_\min(n)$ be the smallest such $m$, where $\phi$ is Euler's
totient function. Investigate
$$
  \max_{n\leq x}\frac{f_\max(n)}{f_\min(n)}.
$$

GPT-5.5 Pro (prompted by Price) has proved (see also the comments for a summary) that
$$
\max_{n\leq x}\frac{f_{\max}(n)}{f_{\min}(n)}=(e^\gamma+o(1))\log\log x.
$$

A Lean formalisation of the reduction exists, conditional on Mertens' product theorem and
Linnik's theorem; see the
[formal proof](https://github.com/Shashi456/erdos-formalizations/blob/main/Erdos/P694/Proof.lean).

The extrema are only required on nonempty fibres of the totient (values such as $3$ have no
preimage), and the identity is asked for sufficiently large $x$: at $x = 1$ the maximum is
$f_\max(1) / f_\min(1) = 2$ while $\log \log 1 = 0$.
-/
@[category research solved, AMS 11]
theorem erdos_694 : ∀ᵉ (fmax : ℕ → ℕ) (fmin : ℕ → ℕ),
      (∀ n, (∃ m, Nat.totient m = n) → IsGreatest (Nat.totient ⁻¹' {n}) (fmax n)) →
      (∀ n, (∃ m, Nat.totient m = n) → IsLeast (Nat.totient ⁻¹' {n}) (fmin n)) →
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ᶠ x : ℕ in atTop,
          sSup { (fmax n : ℝ) / fmin n | (n : ℕ) (_ : n ≤ x) (_ : ∃ m, Nat.totient m = n) } =
            (exp eulerMascheroniConstant + o x) * log (log (x : ℝ)) := by
  sorry

#well_defined_obligations erdos_694
attribute [well_defined by all_goals try wd_eventually] erdos_694

/--
Carmichael has asked whether there is an integer $n$ for which $\phi(m) = n$ has
exactly one solution, that is $\frac{f_\max(n)}{f_\min(n)} = 1$.
-/
@[category research open, AMS 11]
theorem erdos_694.variants.carmichael :
    answer(sorry) ↔ ∃ n > 0, ∃! m, Nat.totient m = n := by
  sorry

#well_defined_obligations erdos_694.variants.carmichael
attribute [well_defined] erdos_694.variants.carmichael

/--
Erdős has proved that if there exists an integer $n$ for which $\phi(m) = n$ has
exactly one solution, then there must be infinitely many such $n$.
-/
@[category research solved, AMS 11]
theorem erdos_694.variants.inf_unique (h : ∃ n > 0, ∃! m, Nat.totient m = n) :
    { n | ∃! m, Nat.totient m = n }.Infinite := by
  sorry

#well_defined_obligations erdos_694.variants.inf_unique
attribute [well_defined] erdos_694.variants.inf_unique

end Erdos694
