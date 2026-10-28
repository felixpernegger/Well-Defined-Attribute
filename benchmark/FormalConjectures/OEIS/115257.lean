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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/115257.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Partial sums of $\binom{2n}{n}^2$

$$a(n) = \sum_{k=0}^n \binom{2k}{k}^2$$

*References:*
- [A115257](https://oeis.org/A115257)
-/

/-! Mirrored from `FormalConjectures/OEIS/115257.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA115257

open Polynomial

/--
The primary defining sequence `a`.
Partial sums of $\binom{2n}{n}^2$.
-/
@[well_defined]
def a (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum (fun k => (Nat.centralBinom k) ^ 2)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 5 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 41 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 441 := by rfl

/-- The polynomial $\sum_{k=0}^{n} \binom{2k}{k}^2 x^k$ over $\mathbb{Q}$. -/
@[well_defined]
noncomputable
def polyP (n : ℕ) : Polynomial ℚ :=
  (Finset.range (n + 1)).sum (fun k => C ((Nat.centralBinom k : ℚ) ^ 2) * X ^ k)

/-- The polynomial $\sum_{k=0}^{n} \frac{\binom{2k}{k}^2}{k+1} x^k$ over $\mathbb{Q}$. -/
@[well_defined if [∀ x ∈ Finset.range (n + (1 : ℕ)), (↑x : ℚ) + (1 : ℚ) ≠ (0 : ℚ)]
  by all_goals try wd_conds]
noncomputable
def polyQ (n : ℕ) : Polynomial ℚ :=
  (Finset.range (n + 1)).sum (fun k => C (((Nat.centralBinom k : ℚ) ^ 2) / (k + 1 : ℚ)) * X ^ k)

/--
Conjecture: For any positive integer n, the polynomials Sum_{k=0}^n binomial(2k,k)^2*x^k
and Sum_{k=0}^n binomial(2k,k)^2*x^k/(k+1) are irreducible over the field of rational numbers.
- Zhi-Wei Sun, Mar 23 2013
-/
@[category research open, AMS 11]
theorem conjecture :
  ∀ (n : ℕ), 1 ≤ n → Irreducible (polyP n) ∧ Irreducible (polyQ n) := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA115257
