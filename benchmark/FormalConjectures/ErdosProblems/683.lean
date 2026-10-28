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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/683.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false



/-!
# Erdős Problem 683

*References:*
- [erdosproblems.com/683](https://www.erdosproblems.com/683)
- [Er34] Erdős, Paul, A Theorem of Sylvester and Schur. J. London Math. Soc. (1934), 282--288.
- [Er55d] Erdős, P., On consecutive integers. Nieuw Arch. Wisk. (3) (1955), 124--128.
- [Er79d] Erdős, P., Some unconventional problems in number theory. Acta Math. Acad. Sci. Hungar. (1979), 71-80.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/683.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/ErdosProblems/961.lean`, which the upstream file imports.

open Filter Real

namespace Erdos961

@[well_defined]
noncomputable def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)

/--
Sylvester and Schur [Er34] proved that every set of $k$ consecutive integers greater than $k$
contains an integer divisible by a prime greater than $k$, i.e. not $(k+1)$-smooth.
-/
@[category research solved, AMS 11]
theorem erdos_961.sylvester_schur (k : ℕ) (hk : 0 < k) : Erdos961Prop k k := by
  sorry

@[category test, AMS 11]
theorem erdos_961.variants.sylvester_schur_1_1 : Erdos961Prop 1 1 := by
  intro m hm
  use m
  constructor
  · simp
  · rw [Nat.mem_smoothNumbers]
    push Not
    intro hm0
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, (Nat.mem_primeFactorsList hm0).mpr ⟨hp, hpm⟩, hp.two_le⟩

/-- There exists $n$ such that `Erdos961Prop k n` holds. -/
@[category research solved, AMS 11]
theorem erdos_961.variants.well_defined (k : ℕ) (hk : 0 < k): ∃ n, Erdos961Prop k n := by
  use k
  exact erdos_961.sylvester_schur k hk

/--
For $k$, let $f(k)$ be the minimal $n$ such that every set of $n$ consecutive integers $>k$ contains
an integer divisible by a prime $>k$, i.e. not $(k+1)$-smooth.
-/
@[well_defined]
noncomputable def f (k : ℕ) : ℕ :=
  open scoped Classical in
  if hk : 0 < k then Nat.find (erdos_961.variants.well_defined k hk) else 0

/--
It is conjectured that $f(k) \ll (\log k)^O(1)$.
-/
@[category research open, AMS 11]
theorem erdos_961 : answer(sorry) ↔ ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, f k < log k ^ C := by
  sorry

/--
Erdos [Er55d] proved $f(k) < 3 \frac{k}{\log k}$ for sufficiently large $k$.
-/
@[category research solved, AMS 11]
theorem erdos_961.variants.erdos_upper_bound :
    ∀ᶠ k in atTop, f k < 3 * k / log k := by
  sorry

/--
Jutila [Ju74], and Ramachandra--Shorey [RaSh73] proved a stronger upper bound
$f(k) \ll \frac{\log \log \log k}{\log \log k} \frac{k}{\log k}$.
-/
@[category research solved, AMS 11]
theorem erdos_961.variants.jutila_ramachandra_shorey_upper_bound :
    (fun k => (f k : ℝ)) =O[atTop] fun k => log (log (log k)) / log (log k) * (k / log k) := by
  sorry

end Erdos961

namespace Erdos683

open Filter Real Erdos961

/--
Let $P(n, k)$ be the largest prime factor of $\binom{n}{k}$.
-/
@[well_defined if [n.choose k ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def P (n k : ℕ) : ℕ := (n.choose k).primeFactors.sup id

/--
Let $P(n, k)$ be the largest prime factor of $\binom{n}{k}$.
There exists $c > 0$ such that $P(n, k) \ge \min(n - k + 1, k^{1 + c})$ for all $0 < k \le n/2$.

Erdős stated this for $1 \le k \le n$ with the bound $\min(n-k+1, k^{1+c})$ [Er79d]. The
minimum is needed even for $k \le n/2$: at $n = 2k$ every prime factor of $\binom{2k}{k}$ is at
most $2k$, so $P(n, k) \ge k^{1+c}$ fails for large $k$. The range $k \le n/2$ is natural
(cf. [#961](https://www.erdosproblems.com/961) and the
[discussion](https://www.erdosproblems.com/forum/discuss/683)).
-/
@[category research open, AMS 11]
theorem erdos_683 : answer(sorry) ↔
    ∃ c > (0 : ℝ), ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
      (P n k : ℝ) ≥ min (↑(n - k + 1) : ℝ) ((k : ℝ) ^ (1 + c)) := by
  sorry

-- intended truncation: `k ≤ n / 2` is `k ≤ ⌊n / 2⌋`, i.e. `2 * k ≤ n`.
#well_defined_obligations erdos_683
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact (Nat.choose_pos (by omega)).ne'
  ] erdos_683

/--
Sylvester and Schur [Er34] proved that $P(n, k) > k$ for $k \le n/2$.
-/
@[category research solved, AMS 11]
theorem erdos_683.variant.sylvester_schur :
    ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 → P n k > k := by
  sorry

-- intended truncation: as `erdos_683` (`k ≤ n / 2`).
#well_defined_obligations erdos_683.variant.sylvester_schur
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact (Nat.choose_pos (by omega)).ne'
  ] erdos_683.variant.sylvester_schur

/--
Erdős [Er55d] improved this to $P(n, k) \gg \min(n - k + 1, k \log k)$ for $k \le n/2$. The
minimum cannot be dropped: at $n = 2k$ one has $P(n, k) \le 2k$.
-/
@[category research solved, AMS 11]
theorem erdos_683.variant.erdos_log :
    ∃ c > 0, ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
      (P n k : ℝ) ≥ min (↑(n - k + 1) : ℝ) (c * k * Real.log k) := by
  sorry

-- intended truncation: as `erdos_683` (`k ≤ n / 2`).
#well_defined_obligations erdos_683.variant.erdos_log
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact (Nat.choose_pos (by omega)).ne'
  ] erdos_683.variant.erdos_log

/--
Standard heuristics suggest that $P(n, k) > \min(n - k + 1, e^{c\sqrt{k}})$ for some constant
$c > 0$.
-/
@[category research open, AMS 11]
theorem erdos_683.variant.exp_sqrt :
    ∃ c > 0, ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
      (P n k : ℝ) > min (↑(n - k + 1) : ℝ) (Real.exp (c * Real.sqrt k)) := by
  sorry

-- intended truncation: as `erdos_683` (`k ≤ n / 2`).
#well_defined_obligations erdos_683.variant.exp_sqrt
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try exact (Nat.choose_pos (by omega)).ne'
  ] erdos_683.variant.exp_sqrt

-- TODO: Erdos 683 and 961 are equivalent.

end Erdos683
