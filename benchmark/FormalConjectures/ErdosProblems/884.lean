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
module

public import FormalConjecturesUtil
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/884.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.


/-!
# Erdős Problem 884

*References:*
- [erdosproblems.com/884](https://www.erdosproblems.com/884)
- [Tao25](https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf)
- [Larsen](https://github.com/Larsen-Daniel/Erdos-884/blob/main/884.pdf)
-/

@[expose] public section

/-! Mirrored from `FormalConjectures/ErdosProblems/884.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos884

-- port: helper lemmas for the obligations of the divisor sums below (old's dumped conditions).
/-- The set of divisors of `n ≠ 0` is `n.divisors`. -/
theorem setOf_dvd_eq {n : ℕ} (h : n ≠ 0) : {x | x ∣ n} = (n.divisors : Set ℕ) := by
  ext; simp [h]

/-- An index below the number of divisors of `n ≠ 0` is below the `encard` of the divisors. -/
theorem lt_encard_dvd {n i : ℕ} (h : n ≠ 0) (hi : i < n.divisors.card) :
    (i : ℕ∞) < {x | x ∣ n}.encard := by
  rw [setOf_dvd_eq h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hi

/-- `Nat.nth (· ∣ n)` is strictly increasing below the number of divisors of `n ≠ 0`. -/
theorem nth_dvd_sub_ne_zero {R : Type*} [AddGroupWithOne R] [CharZero R] {n i j : ℕ} (h : n ≠ 0)
    (hij : i < j) (hj : j < n.divisors.card) :
    (Nat.nth (· ∣ n) j : R) - Nat.nth (· ∣ n) i ≠ 0 := by
  refine sub_ne_zero.2 (Nat.cast_injective.ne (Nat.nth_lt_nth' hij fun hf => ?_).ne')
  rwa [show hf.toFinset = n.divisors by ext; simp [h]]

/-- `lt_encard_dvd` for an index `i` and `i + 1` below the number of divisors. -/
theorem lt_encard_dvd_of_lt_pred {n i : ℕ} (h : n ≠ 0) (hi : i < n.divisors.card - 1) :
    (i : ℕ∞) < {x | x ∣ n}.encard ∧ ((i + 1 : ℕ) : ℕ∞) < {x | x ∣ n}.encard :=
  ⟨lt_encard_dvd h (by omega), lt_encard_dvd h (by omega)⟩

/-- `nth_dvd_sub_ne_zero` for consecutive indices. -/
theorem nth_dvd_succ_sub_ne_zero {R : Type*} [AddGroupWithOne R] [CharZero R] {n i : ℕ}
    (h : n ≠ 0) (hi : i < n.divisors.card - 1) :
    (Nat.nth (· ∣ n) (i + 1) : R) - Nat.nth (· ∣ n) i ≠ 0 :=
  nth_dvd_sub_ne_zero h (Nat.lt_succ_self _) (by omega)

/-- `n ≠ 0` has a divisor. -/
theorem one_le_card_divisors {n : ℕ} (h : n ≠ 0) : 1 ≤ n.divisors.card :=
  Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 h⟩

/--
The sum $\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i}$ over all pairs of
divisors $d_i < d_j$ of $n$.
-/
-- port: the dumped conditions (all `n ≠ 0`, under the binders of the sums) replaced by `n ≠ 0`;
-- the obligations of `Nat.nth` and of the division are proved with the lemmas above.
@[well_defined if n ≠ 0 by
  all_goals try (
    wd_split
    all_goals first
      | exact h_wd
      | exact lt_encard_dvd h_wd (Fin.isLt _)
      | exact lt_encard_dvd h_wd ((Fin.isLt _).trans (Fin.isLt _))
      | exact nth_dvd_sub_ne_zero h_wd (Fin.isLt _) (Fin.isLt _))]
noncomputable abbrev sumDivisorInvPairwiseDifference (n : ℕ) : ℝ :=
    ∑ j : Fin n.divisors.card, ∑ i : Fin  j,
    (1 : ℚ) / (Nat.nth (· ∣ n) j - Nat.nth (· ∣ n) i )

/--
The sum $\sum_{1 \le i < \tau(n)} \frac{1}{d_{i + 1} - d_i}$ over consecutive
divisors of $n$.
-/
-- port: the dumped conditions (all `n ≠ 0`, under the binders of the sum) replaced by `n ≠ 0`;
-- the obligations of `Nat.nth`, of `card - 1` and of the division are proved with the lemmas above.
@[well_defined if n ≠ 0 by
  all_goals try (
    wd_split
    all_goals first
      | exact h_wd
      | exact one_le_card_divisors h_wd
      | exact (lt_encard_dvd_of_lt_pred h_wd (Fin.isLt _)).1
      | exact (lt_encard_dvd_of_lt_pred h_wd (Fin.isLt _)).2
      | exact nth_dvd_succ_sub_ne_zero h_wd (Fin.isLt _))]
noncomputable abbrev sumDivisorInvConsecutiveDifference (n : ℕ) : ℝ :=
    ∑ i : Fin (n.divisors.card - 1),
    (1 : ℚ) / (Nat.nth (· ∣ n) (i + 1) - Nat.nth (· ∣ n) i)

-- Passes since `(1 + g) x` is checked as `1 x + g x` (`1f27d161`): the divisor sums are junk only
-- at `n = 0` (`Nat.divisors 0 = ∅`), which the asymptotic `≪` excludes. Before, `1 + g` was
-- checked everywhere (`∀ n, n ≠ 0`, triaged `junk, benign`); old: reported at `erdos_884` and
-- `erdos_884_false_of_hardy_littlewood`, which pass too.
/--
For a natural number n, let $1 = d_1 < \dotsc < d_{\tau(n)} = n$ denote the divisors of $n$
in increasing order.
Does it hold that
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \ll 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i}$
for $n \to \infty$, i.e.
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \in O \left( 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i} \right)$?

This conjecture has been **disproved**:
- In September 2025, Terence Tao gave a conditional _negative_ answer assuming the prime tuples
  conjecture, see `erdos_884_false_of_hardy_littlewood` for this implication.
- Daniel Larsen subsequently gave an unconditional disproof.
-/
@[well_defined by all_goals try wd_eventually]
def Erdos884Prop : Prop :=
    sumDivisorInvPairwiseDifference ≪ 1 + sumDivisorInvConsecutiveDifference

/--
For a natural number n, let $1 = d_1 < \dotsc < d_{\tau(n)} = n$ denote the divisors of $n$
in increasing order.
Does it hold that
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \ll 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i}$
for $n \to \infty$, i.e.
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \in O \left( 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i} \right)$?

This conjecture has been **disproved**:
- In September 2025, Terence Tao gave a conditional _negative_ answer assuming the prime tuples
  conjecture, see `erdos_884_false_of_hardy_littlewood` for this implication.
- Daniel Larsen subsequently gave an
  [unconditional disproof](https://github.com/Larsen-Daniel/Erdos-884/blob/main/884.pdf).

*Reference:* [erdosproblems.com/884](https://www.erdosproblems.com/884)
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/Jayyhk/erdos-lean/blob/f8a51976fd2e66a52b4928c109fb9ae877a1a507/problems/884/Erdos884.lean"]
theorem erdos_884 :
    answer(False) ↔ Erdos884Prop := by
  sorry

-- port: passes in new; old: `junk, benign` through `Erdos884Prop`, whose junk is now reported
-- (and triaged) at `Erdos884Prop` itself.
#well_defined_obligations erdos_884
attribute [well_defined] erdos_884

/--
In September 2025, Terence Tao gave a conditional _negative_ answer to Erdős problem 884,
disproving it under the assumption of the *qualitative Hardy–Littlewood prime tuples
conjecture*, see Conjecture 1.1 and Theorem 1.1 of
[Tao25](https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf).

The qualitative conjecture states that for every admissible tuple $(h_1, \dotsc, h_k)$ of
integers, i.e. one which avoids at least one residue class modulo $p$ for every prime $p$,
there are infinitely many natural numbers $n$ such that $n + h_1, \dotsc, n + h_k$ are all
prime. Unlike the full Hardy–Littlewood conjecture, it does not give an asymptotic for the
number of such $n$.
-/
@[category research solved, AMS 11]
theorem erdos_884_false_of_hardy_littlewood
    (hHL : ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
      {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite) :
    ¬Erdos884Prop := by
  sorry

-- port: passes in new; old: `junk, benign` through `Erdos884Prop`, whose junk is now reported
-- (and triaged) at `Erdos884Prop` itself.
#well_defined_obligations erdos_884_false_of_hardy_littlewood
attribute [well_defined] erdos_884_false_of_hardy_littlewood

end Erdos884
