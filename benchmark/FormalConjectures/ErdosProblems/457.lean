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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/457.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false


/-!
# Erdős Problem 457

*Reference:* [erdosproblems.com/457](https://www.erdosproblems.com/457)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/457.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos457

/--
Is there some $\epsilon > 0$ such that there are infinitely
many $n$ where all primes $p \le (2 + \epsilon) \log n$ divide
$$
  \prod_{1 \le i \le \log n} (n + i)?
$$

This was formalized in Lean by Baretto and van Doorn using Aristotle.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/Woett/Lean-files/blob/main/ErdosProblem457.lean"]
theorem erdos_457 : answer(True) ↔ ∃ ε > (0 : ℝ),
    { (n : ℕ) | ∀ (p : ℕ), p ≤ (2 + ε) * Real.log n → p.Prime →
      p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) }.Infinite := by
  sorry

-- junk, benign: `log n` is junk only at `n = 0` (`log 0 = 0`, as `log 1`), which adds at most one
-- element to a set that has to be infinite.
#well_defined_obligations erdos_457
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  ] erdos_457

/-- Let $q(n, k)$ denote the least prime which does not divide
$\prod_{1 \le i \le k}(n + i)$. -/
@[well_defined if [∀ (n : ℕ), Nat.Prime n → (0 : ℝ) ≤ k,
    ∀ (n : ℕ), Nat.Prime n → ∀ (x : ℕ), (0 : ℝ) ≤ k]
  by all_goals try wd_conds]
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

/--
More generally, let $q(n, k)$ denote the least prime which
does not divide $\prod_{1 \le i \le k}(n + i)$. This
problem asks whether $q(n, \log n) \ge (2 + \epsilon) \log n$
infinitely often.
-/
@[category research open, AMS 11]
theorem erdos_457.variants.qnk : answer(sorry) ↔ ∃ ε > (0 : ℝ),
    { (n : ℕ) | (2 + ε) * Real.log n ≤ q n (Real.log n) }.Infinite := by
  sorry

-- junk, benign: as `erdos_457`, `log n` at `n = 0` only (one element of a set that is to be infinite).
#well_defined_obligations erdos_457.variants.qnk
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  ] erdos_457.variants.qnk

/--
Taking $n$ to be the product of primes
between $\log n$ and $(2 + o(1)) \log n$ gives an example where
$$
  q(n, \log n) \ge (2 + o(1)) \log n.
$$
Can one prove that $q(n, \log n) < (1 - \epsilon) (\log n)^2$
for all large $n$ and some $\epsilon > 0$?
-/
@[category research open, AMS 11]
theorem erdos_457.variants.one_sub : answer(sorry) ↔ ∃ ε > (0 : ℝ),
    ∀ᶠ n in Filter.atTop, q n (Real.log n) < (1 - ε) * Real.log n ^ 2 := by
  sorry

#well_defined_obligations erdos_457.variants.one_sub
attribute [well_defined by all_goals try wd_eventually] erdos_457.variants.one_sub

end Erdos457
