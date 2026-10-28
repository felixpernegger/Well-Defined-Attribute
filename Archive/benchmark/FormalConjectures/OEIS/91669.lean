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
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Primality and primitive root property from divisibility $n \mid (a(n-1) + 2^{n-2})$

$a(n) = \frac{2^{n-1}}{n!} \prod_{k=1}^{n-1} (2^k-1)$.
The sequence $a(n)$ is composed of natural numbers, thus we define it
as a function $\mathbb{N} \to \mathbb{N}$.

*References:*
- [A091669](https://oeis.org/A091669)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/

/-! Mirrored from `FormalConjectures/OEIS/91669.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA91669


open Nat BigOperators

/--
$a(n) = \frac{2^{n-1}}{n!} \prod_{k=1}^{n-1} (2^k-1)$.
The sequence $a(n)$ is composed of natural numbers, thus we define it
as a function $\mathbb{N} \to \mathbb{N}$.
-/
@[well_defined for body]
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 -- Sequence is defined for n >= 1.
  else
    let n_pred : ℕ := n.pred

    -- The numerator of the expression. Both factors are in ℕ.
    let numerator : ℕ := (2 ^ n_pred) * (Finset.Ico 1 n).prod (fun k => 2 ^ k - 1)

    -- The denominator is $n!$.
    let denominator : ℕ := n.factorial

    -- The division is exact, since the result is an integer sequence.
    numerator / denominator

well_defined_iff (n : ℕ) : a n if [] := by
  intro n
  wd_unfold
  simp only [iff_true]
  refine ⟨fun h => Nat.pos_of_ne_zero h, fun _ _ _ => Nat.one_le_two_pow, fun _ => ?_,
    fun _ => Nat.factorial_ne_zero _⟩
  -- sorry: the division is exact: `v₂(n!) ≤ n - 1`, and for odd `p ≤ n`, `v_p(n!) ≤ ⌊(n-1)/(p-1)⌋`
  -- (Legendre), which is at most the number of `k < n` with `ord_p 2 ∣ k`, i.e. with `p ∣ 2 ^ k - 1`.
  sorry


@[category test, AMS 11]
lemma a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
lemma a_2 : a 2 = 1 := by rfl

@[category test, AMS 11]
lemma a_3 : a 3 = 2 := by rfl

@[category test, AMS 11]
lemma a_4 : a 4 = 7 := by rfl

@[category test, AMS 11]
lemma a_5 : a 5 = 42 := by rfl


/--
Conjecture (for $n > 2$): if $n \mid a(n-1) + 2^{n-2}$, then $n$ is a prime with primitive root 2 (A001122). - _Amiram Eldar_ and _Thomas Ordowski_, Jan 19 2020

A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/91669.wip.lean#L250"]
theorem prime_and_primitive_root_of_dvd (n : ℕ) (hn : n > 2) : n ∣ (a (n - 1) + 2 ^ (n - 2)) →
    Nat.Prime n ∧ IsPrimitiveRoot (2 : ZMod n) (Nat.totient n) := by
    sorry

#well_defined_obligations prime_and_primitive_root_of_dvd
prove_well_defined prime_and_primitive_root_of_dvd

end OeisA91669
