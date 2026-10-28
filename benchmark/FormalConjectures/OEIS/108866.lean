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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/108866.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Numerator of $\sum_{k=1}^n 2^k/k$.

Conjecture: for $n > 3$,
$\textrm{numerator}(-2/n + \sum_{k=1}^{n} \frac{2^k}{k}) == 0 (\textrm{mod} n^2)$
if and only if n is prime.

*References:*
- [A108866](https://oeis.org/A108866)
-/

/-! Mirrored from `FormalConjectures/OEIS/108866.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA108866

/--
The primary defining sequence `a`.
a n is the numerator of $\sum_{k=1}^n \frac{2^k}{k}$.
-/
@[well_defined if [∀ x ∈ Finset.range n, (↑x : ℚ) + (1 : ℚ) ≠ (0 : ℚ)]
  by all_goals try wd_conds]
noncomputable def a (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)).num.natAbs

local macro "eval_a" : tactic => `(tactic| (delta a; norm_num))

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by eval_a

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by eval_a

@[category test, AMS 11]
theorem a_3 : a 3 = 20 := by eval_a

@[category test, AMS 11]
theorem a_4 : a 4 = 32 := by eval_a

/--
The rational number inside the numerator function in the conjecture.
$$ -\frac{2}{n} + \sum_{k=1}^n \frac{2^k}{k} $$
-/
-- Guarded by `n > 0`; `i + 1 ≠ 0`.
@[well_defined by exact Nat.cast_ne_zero.2 (by omega)]
noncomputable def ratExpression (n : ℕ) : ℚ :=
  if n > 0 then
    (-2 : ℚ) / (n : ℚ) + ∑ i ∈ (Finset.range n), (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)
  else
    0

/--
Conjecture: for $n > 3$,
$\textrm{numerator}(-2/n + \sum_{k=1}^{n} \frac{2^k}{k}) == 0 (\textrm{mod} n^2)$
if and only if n is prime.
-/
@[category research open, AMS 11]
theorem conjecture {n : ℕ} (hn : n > 3) :
    (ratExpression n).num ≡ 0 [ZMOD (n^2 : ℤ)] ↔ n.Prime := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA108866
