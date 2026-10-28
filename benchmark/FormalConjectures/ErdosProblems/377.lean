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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/377.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 377

*Reference:* [erdosproblems.com/377](https://www.erdosproblems.com/377)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/377.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter

open scoped Topology

namespace Erdos377

/--
The sum of the inverses of all primes smaller than $n$, which don't divide the central
binom coefficient.
-/
@[well_defined if [∀ x ∈ {p ∈ Finset.Icc (1 : ℕ) n | Nat.Prime p}, ¬x ∣ n.centralBinom → (↑x : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable abbrev sumInvPrimesNotDvdCentralBinom (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n with p.Prime, if p ∣ n.centralBinom then 0 else (1 : ℝ) / p

/--
Is there some absolute constant $C > 0$ such that
$$
  \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p} \leq C
$$
for all $n$?
-/
@[category research open, AMS 11]
theorem erdos_377 : answer(sorry) ↔
    ∃ C > (0 : ℝ), ∀ (n : ℕ), sumInvPrimesNotDvdCentralBinom n ≤ C := by
  sorry

#well_defined_obligations erdos_377
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals (rename_i x hx _; exact_mod_cast (Finset.mem_filter.1 hx).2.ne_zero)
  ] erdos_377

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
and
$$
  \gamma_0 = \sum_{k = 2}^{\infty} \frac{\log k}{2^k}
$$
then
$$
  \lim_{x\to\infty} \frac{1}{x}\sum_{n\leq x} f(n) = \gamma_0
$$

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/
@[category research solved, AMS 11]
theorem erdos_377.variants.limit.i (γ₀ : ℝ)
    (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    Tendsto (fun (x : ℕ) => (1 : ℝ) / x * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n)
      atTop (𝓝 γ₀) := by
  sorry

#well_defined_obligations erdos_377.variants.limit.i
attribute [well_defined by all_goals try wd_eventually] erdos_377.variants.limit.i

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
and
$$
  \gamma_0 = \sum_{k = 2}^{\infty} \frac{\log k}{2^k}
$$
then
$$
  \lim_{x\to\infty} \frac{1}{x}\sum_{n\leq x} f(n)^2 = \gamma_0^2
$$

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/
@[category research solved, AMS 11]
theorem erdos_377.variants.limit.ii (γ₀ : ℝ)
    (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    Tendsto (fun (x : ℕ) =>
      (1 : ℝ) / x * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2)
      atTop (𝓝 (γ₀ ^ 2)) := by
  sorry

#well_defined_obligations erdos_377.variants.limit.ii
attribute [well_defined by all_goals try wd_eventually] erdos_377.variants.limit.ii

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
and
$$
  \gamma_0 = \sum_{k = 2}^{\infty} \frac{\log k}{2^k}
$$
then for almost all integers $f(m) = \gamma_0 + o(1)$, i.e. for every $\varepsilon > 0$ the set of
$n$ with $|f(n) - \gamma_0| < \varepsilon$ has natural density one.

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/
@[category research solved, AMS 11]
theorem erdos_377.variants.ae (γ₀ : ℝ) (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    ∀ ε > (0 : ℝ), {n : ℕ | |sumInvPrimesNotDvdCentralBinom n - γ₀| < ε}.HasDensity 1 := by
  sorry

#well_defined_obligations erdos_377.variants.ae
attribute [well_defined] erdos_377.variants.ae

/--
Erdos, Graham, Ruzsa, and Straus proved that if
$$
  f(n) = \sum_{p \leq n} 1_{p\nmid {2n \choose n}}\frac{1}{p}
$$
then there is some constant $c < 1$ such that for all large $n$
$$
  f(n) \leq c \log\log n.
$$

[EGRS75] Erdős, P. and Graham, R. L. and Ruzsa, I. Z. and Straus, E. G., _On the prime factors of $\binom{2n}{n}$_. Math. Comp. (1975), 83-92.
-/
@[category research solved, AMS 11]
theorem erdos_377.variants.ub : ∃ c < (1 : ℝ),
      ∀ᶠ n in atTop, sumInvPrimesNotDvdCentralBinom n ≤ c * (n : ℝ).log.log := by
  sorry

#well_defined_obligations erdos_377.variants.ub
attribute [well_defined by all_goals try wd_eventually] erdos_377.variants.ub

end Erdos377
