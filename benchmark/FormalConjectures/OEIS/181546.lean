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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/181546.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Sum of fourth powers of Fibonacci-like binomial coefficients

The sequence is defined by
$$a(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n-k}{k}^4.$$

*References:*
- [A181546](https://oeis.org/A181546)-/

/-! Mirrored from `FormalConjectures/OEIS/181546.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA181546

open Filter Real

/-- The generalized sum $F(n, L) = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n-k}{k}^L$. -/
-- port: dropped the dump's trivial condition `∀ (x : ℕ), 2 ∣ n`.
@[well_defined if [(2 : ℕ) ∣ n,
    ∀ x ∈ Finset.range (n / (2 : ℕ) + (1 : ℕ)), x ≤ n]]
def F (n L : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), ((n - k).choose k) ^ L

/-- $a(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n-k}{k}^4$. -/
@[well_defined if [well_defined% (OeisA181546.F n (4 : ℕ))]]
def a (n : ℕ) : ℕ := F n 4

/-- Lucas numbers $L(0) = 2, L(1) = 1, L(n) = L(n-1) + L(n-2)$. -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

#well_defined_obligations lucas
attribute [well_defined] lucas

/-- Conjectured limit value for $F(n+1, L) / F(n, L)$. -/
@[well_defined]
noncomputable def limitValue (L : ℕ) : ℝ :=
  (Nat.fib L * sqrt 5 + lucas L) / 2

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 17 := by decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 83 := by decide

/--
Conjecture: Given $F(n,L) = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n-k}{k}^L$, then
$\lim_{n\to\infty} F(n+1,L)/F(n,L) = (\mathrm{Fibonacci}(L)\sqrt{5} + \mathrm{Lucas}(L))/2$ for
$L \ge 0$ where $\mathrm{Fibonacci}(n) = \mathrm{A000045}(n)$ and
$\mathrm{Lucas}(n) = \mathrm{A000032}(n)$.-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/epoch-research/LeanOpenProblems-results/blob/f02efd9a8c5fc6a735d2a90c33e24f7278ce0ffc/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_181546_conjecture_0/Submission/Spec.lean#L1210"]
theorem conjecture (L : ℕ) :
    Tendsto (fun n => (F (n + 1) L : ℝ) / (F n L : ℝ)) atTop (nhds (limitValue L)) := by
  sorry

-- junk, benign: `n / 2` in `F` asks `2 ∣ n`; the floor is the intended `⌊n / 2⌋` of the docstring
-- (intended truncation). The quotient's denominator `F n L ≥ 1` (the term `k = 0`).
#well_defined_obligations conjecture
attribute [well_defined by all_goals try wd_eventually] conjecture

end OeisA181546
