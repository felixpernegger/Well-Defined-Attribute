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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/289411.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false



/-!
# Symmetry of digit sum differences $\operatorname{sign}(S_5(k) - S_1(k))$

a: $\mathrm{a}(n) = \sum_{k=0}^n \mathrm{sign}(\mathrm{A007953}(5k) - \mathrm{A007953}(k))$.
$\mathrm{A007953}(n)$ is the digital sum of $n$ in base 10.
The sequence is non-negative, so the sum over $\mathbb{Z}$ is converted to $\mathbb{N}$.

*References:*
- [A289411](https://oeis.org/A289411)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
- [A007953](https://oeis.org/A007953)
-/

/-! Mirrored from `FormalConjectures/OEIS/289411.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA289411


open Nat

/--
a: $\mathrm{a}(n) = \sum_{k=0}^n \mathrm{sign}(\mathrm{A007953}(5k) - \mathrm{A007953}(k))$.
$\mathrm{A007953}(n)$ is the digital sum of $n$ in base 10.
The sequence is non-negative, so the sum over $\mathbb{Z}$ is converted to $\mathbb{N}$.
-/
@[well_defined if [∀ x ∈ Finset.range (n + (1 : ℕ)), (2 : ℕ) ≤ (10 : ℕ),
    (0 : ℤ) ≤ ∑ k ∈ Finset.range (n + (1 : ℕ)), (HSub.hSub (α := ℤ) (↑((fun (m : ℕ) ↦ (Nat.digits (10 : ℕ) m).sum) ((5 : ℕ) * k)) : ℤ) (↑((fun (m : ℕ) ↦ (Nat.digits (10 : ℕ) m).sum) k) : ℤ)).sign]
  by all_goals try wd_conds]
def a (n : ℕ) : ℕ :=
  let digital_sum_ten (m : ℕ) : ℕ := (Nat.digits 10 m).sum
  (Finset.range (n + 1)).sum (fun k =>
    Int.sign ((digital_sum_ten (5 * k) : ℤ) - (digital_sum_ten k : ℤ)))
  |>.toNat



@[category test, AMS 11]
lemma a_0 : a 0 = 0 := by decide

@[category test, AMS 11]
lemma a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
lemma a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
lemma a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
lemma a_4 : a 4 = 0 := by decide


/--
Conjecture: For $k \ge 1$, let $m_k = 10^k / 2 - 1$. Then for $i = 0, \ldots, m_k$, we have $a(m_k - i) = a(m_k + i)$.

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/289411.wip.lean#L167"]
theorem a_symm (k : ℕ) (hk : 0 < k) :
    let m_k : ℕ := (10 ^ k) / 2 - 1
    ∀ i : ℕ, i ≤ m_k → a (m_k - i) = a (m_k + i) := by
    sorry

-- UNRESOLVED: `a n` takes `toNat` of the partial sum `∑ k ≤ n, sign (s(5 k) - s(k))`, which needs
-- the sum to be `≥ 0` ("the sequence is non-negative", says the docstring). True for `n < 3·10^6`
-- (checked numerically, with minimum `0`), but I know no proof; if it failed, the junk clipping to
-- `0` could change the truth of the symmetry statement.
#well_defined_obligations a_symm
attribute [well_defined] a_symm

end OeisA289411
