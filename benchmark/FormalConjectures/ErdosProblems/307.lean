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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/307.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 307

*Reference:* [erdosproblems.com/307](https://www.erdosproblems.com/307)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/307.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos307

open scoped Finset

/--
Are there two finite set of primes $P$ and $Q$ such that

$$
1 = \left( \sum_{p \in P} \frac{1}{p} \right) \left( \sum_{q \in Q} \frac{1}{q} \right)
$$
?

Asked by Barbeau [Ba76].

[Ba76] Barbeau, E. J., _Computer challenge corner: Problem 477: A brute force program._
-/
@[category research open, AMS 11]
theorem erdos_307 : answer(sorry) ↔ ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  sorry

#well_defined_obligations erdos_307
attribute [well_defined by
  all_goals
    intro x hx
    exact_mod_cast (‹∀ p ∈ _, Nat.Prime p› x hx).ne_zero
  ] erdos_307

/--
Instead of asking for sets of primes, ask only that all elements in the sets be relatively coprime.

Cambie has found several examples when this weakened version is true. For example,
$$
1=\left(1+\frac{1}{5}\right)\left(\frac{1}{2}+\frac{1}{3}\right)
$$
and
$$
1=\left(1+\frac{1}{41}\right)\left(\frac{1}{2}+\frac{1}{3}+\frac{1}{7}\right).
$$
-/
@[category textbook, AMS 5 11]
theorem erdos_307.variants.coprime : answer(True) ↔ ∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 < #P ∧ 1 < #Q ∧
    Set.Pairwise P Nat.Coprime ∧ Set.Pairwise Q Nat.Coprime ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  show True ↔ _
  simp only [Finset.mem_inter, not_and, true_iff]
  use {1, 5}, {2, 3}
  norm_num +decide

-- junk, benign: `0 ∉ P ∩ Q` allows `0` in one of the sets, with the junk term `0⁻¹ = 0`;
-- pairwise coprimality then forces that set to be `{0, 1}`, which acts as `{1}`. The statement is
-- an existence claim with the genuine witness `{1, 5}, {2, 3}`, so the junk does not matter.
#well_defined_obligations erdos_307.variants.coprime
attribute [well_defined] erdos_307.variants.coprime

/--
There are no examples known of the weakened coprime version if we insist that $1\not\in P\cup Q$.
-/
@[category research open, AMS 5 11]
theorem erdos_307.variants.coprime_one_notMem : answer(sorry) ↔ ∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 ∉ P ∪ Q ∧
    1 < #P ∧ 1 < #Q ∧ Set.Pairwise P Nat.Coprime ∧ Set.Pairwise Q Nat.Coprime ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  sorry

#well_defined_obligations erdos_307.variants.coprime_one_notMem
attribute [well_defined by
  all_goals
    rename_i _ h1 hP hQ hPc
    intro x hx hx0
    have hx0' : x = 0 := by exact_mod_cast hx0
    subst hx0'
    first
      | (obtain ⟨y, hy, hy0⟩ := Finset.exists_mem_ne hP 0
         have := Nat.coprime_zero_left y |>.1 (hPc hx hy hy0.symm)
         exact h1 (Finset.mem_union_left _ (this ▸ hy)))
      | (obtain ⟨y, hy, hy0⟩ := Finset.exists_mem_ne hQ 0
         have := Nat.coprime_zero_left y |>.1 (h hx hy hy0.symm)
         exact h1 (Finset.mem_union_right _ (this ▸ hy)))
  ] erdos_307.variants.coprime_one_notMem

/--
A machine-checked **barrier** for Erdős 307 (Bonfioli, 2026): any solution with `Q` nonempty uses at
least 59 primes in total, and `(∏_{p ∈ P} p)² ≥ 4·10¹¹²` — i.e. `∏_{p ∈ P} p ≥ 2·10⁵⁶` (and, by
symmetry, the same for `∏ Q`); so no solution lies below a prime-product of `2.09·10⁵⁶`. The full
`sorry`-free proof is in the linked repository (`Closed.lean`): the left conjunct is `card_ge_59`,
the right is `erdos307_barrier_closed`. Both depend on `propext, Classical.choice, Quot.sound` and
nothing further: the evaluation of the first 59 primes is kernel-checked by `decide`, so no
`native_decide` enters this statement.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
"https://github.com/ElVec1o/erdos307/blob/76d242b024102f32d8411c714be4ad140a8b7c4b/lean/Erdos307/Closed.lean#L121"]
theorem erdos_307.barrier {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) (hQne : Q.Nonempty)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    59 ≤ #(P ∪ Q) ∧ (4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2 := by
  sorry

#well_defined_obligations erdos_307.barrier
attribute [well_defined by
  all_goals
    intro x hx
    exact_mod_cast (‹∀ p ∈ _, Nat.Prime p› x hx).ne_zero
  ] erdos_307.barrier

/--
A stronger machine-checked **barrier** (Bonfioli, 2026), closing the 59-prime level: any solution of
Erdős 307 in fact uses at least `60` primes in total. The full `sorry`-free proof is `erdos307_sixty`
in the linked repository (`Sixty.lean` at tag `v1.1.1`); its only non-logical input is a `native_decide`
depth-first search establishing that no admissible 59-prime support survives the Pythagorean
`plus`-value square test, with axioms `propext, Classical.choice, Quot.sound` together with that
`native_decide`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
"https://github.com/ElVec1o/erdos307/blob/080164a8db2eeb20f65c362894ec93f12448609a/lean/Erdos307/Sixty.lean#L367"]
theorem erdos_307.barrier_sixty {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    60 ≤ #(P ∪ Q) := by
  sorry

#well_defined_obligations erdos_307.barrier_sixty
attribute [well_defined by
  all_goals
    intro x hx
    exact_mod_cast (‹∀ p ∈ _, Nat.Prime p› x hx).ne_zero
  ] erdos_307.barrier_sixty

end Erdos307
