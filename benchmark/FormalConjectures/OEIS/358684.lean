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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/358684.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Factor bounds for Fermat numbers

$a(n)$ is the minimum integer $k$ such that the smallest prime factor of the
$n$-th Fermat number exceeds $2^{2^n - k}$.

*References:*
- [A358684](https://oeis.org/A358684)
- [SA22](https://doi.org/10.26493/2590-9770.1473.ec5) Lorenzo Sauras-Altuzarra, *Some properties of the factors of Fermat numbers*, Art Discrete Appl. Math. (2022).
-/

/-! Mirrored from `FormalConjectures/OEIS/358684.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA358684

open Nat

-- port: moved above `a`, whose check (at its definition) uses it.
/--
The log2 of the smallest prime factor of $F_n$ is at most $2^n$.
-/
@[category textbook, AMS 11]
private lemma log2_minFac_le (n : ℕ) : log2 (fermatNumber n).minFac ≤ 2^n := by
  rw [log2_eq_log_two]
  refine (log_mono_right (minFac_le (by rw [fermatNumber]; norm_num))).trans_eq ?_
  rw [fermatNumber, log_eq_of_pow_le_of_lt_pow (le_add_right _ _)]
  rw [pow_succ, mul_two]
  gcongr
  exact one_lt_pow (by norm_num) (by norm_num)

#well_defined_obligations log2_minFac_le
attribute [well_defined by
  · exact fermatNumber_ne_one n
  · exact (minFac_pos _).ne'
  ] log2_minFac_le

/--
A358684: $a(n)$ is the minimum integer $k$ such that the smallest prime factor of the $n$-th Fermat
number exceeds $2^{2^n - k}$.
Let $F_n = 2^{2^n} + 1$ be the $n$-th Fermat number, and $P_n$ be its smallest prime factor.
The definition of $a(n)$ is equivalent to the closed form:
$$a(n) = 2^n - \lfloor \log_2(P_n) \rfloor$$
where $P_n = \operatorname{minFac}(\operatorname{fermatNumber} n)$.
The subtraction is defined in $\mathbb{N}$ and is safe
 since $P_n \le F_n$, implying $\log_2 P_n < 2^n$.
-/
-- `F_n ≥ 3`, and `log2 P_n ≤ 2 ^ n` (`log2_minFac_le`).
@[well_defined by
  all_goals first
    | exact fermatNumber_ne_one n
    | exact (minFac_pos _).ne'
    | exact log2_minFac_le n]
def a (n : ℕ) : ℕ :=
  letI pn := minFac (fermatNumber n)
  (2 ^ n) - (log2 pn)

/--
The "original" definition: $a'(n)$ is the minimum $k$ such that $P_n > 2^{2^n - k}$.
We use `Nat.find` which returns the smallest natural number satisfying a predicate.
-/
@[well_defined if [∀ (n_1 : ℕ), n.fermatNumber ≠ (1 : ℕ),
    ∀ (n_1 : ℕ), n_1 ≤ (2 : ℕ) ^ n]
  by all_goals try wd_conds]
noncomputable def a' (n : ℕ) : ℕ :=
  letI Pn := minFac (fermatNumber n)
  Nat.find (show ∃ k, Pn > 2 ^ (2 ^ n - k) from by
    use 2^n
    simp only [tsub_self, pow_zero]
    simp [Pn]
    unfold Nat.fermatNumber
    exact (Nat.minFac_prime (by norm_num)).one_lt
  )



/--
The minimization definition is equivalent to the closed form.
-/
@[category API, AMS 11]
theorem a_equiv_a' (n : ℕ) : a n = a' n := by
  unfold a a'; set Pn := (fermatNumber n).minFac
  rw [Eq.comm, Nat.find_eq_iff]
  constructor
  · rw [tsub_tsub_cancel_of_le (log2_minFac_le n), log2_eq_log_two]
    refine lt_of_le_of_ne (pow_log_le_self 2 (Nat.Prime.ne_zero (minFac_prime ?_))) fun h => ?_
    · rw [fermatNumber]
      norm_num
    · have hPn : Pn.Prime := minFac_prime (by rw [fermatNumber]; norm_num)
      have hnz := log2_eq_log_two ▸ (Nat.log_pos one_lt_two hPn.two_le).ne'
      refine (Nat.not_even_iff_odd.mpr <| (odd_pow_iff hnz).mp ?_) even_two
      rw [log2_eq_log_two, h]
      exact Odd.of_dvd_nat (odd_fermatNumber n) (minFac_dvd _)
  · intro m hm; simp only [not_lt]
    rw [lt_tsub_iff_left] at hm
    rw [log2_eq_log_two] at hm
    refine (lt_pow_succ_log_self (b:=2) (by norm_num) _).le.trans ?_
    apply Nat.pow_le_pow_right (by norm_num)
    apply le_tsub_of_add_le_right
    have := succ_le_of_lt hm
    omega

-- ported: `norm_num [a]` already closes the goal in Mathlib v4.35 (dropped `; simp [log2_def]`).
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by norm_num [a]

-- ported: `norm_num [a]` already closes the goal in Mathlib v4.35 (dropped `; simp [log2_def]`).
@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by norm_num [a]

-- ported: `norm_num [a]` already closes the goal in Mathlib v4.35 (dropped `; simp [log2_def]`).
@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by norm_num [a]

-- ported: `norm_num` already closes the goal in Mathlib v4.35 (dropped `decide`).
@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by
  unfold a Nat.fermatNumber
  norm_num

-- ported: `norm_num` already closes the goal in Mathlib v4.35 (dropped `decide`).
@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by
  unfold a Nat.fermatNumber
  norm_num

-- ported: `norm_num` already closes the goal in Mathlib v4.35 (dropped `decide`).
@[category test, AMS 11]
theorem a_5 : a 5 = 23 := by
  unfold a Nat.fermatNumber
  norm_num

@[category test, AMS 11]
theorem a_6 : a 6 = 46 := by
  sorry --this was previously proven using `native_decide`

@[category test, AMS 11]
theorem a_7 : a 7 = 73 := by
  sorry

/--
Conjecture: the dyadic valuation of A93179(n) - 1 does not exceed 2^n - a(n).

A93179(n) is minFac(fermatNumber n), the smallest prime factor of the n-th Fermat number.
The conjecture states that if $P_n$ is the smallest prime factor of the $n$-th Fermat number,
then $\nu_2(P_n - 1) \le 2^n - a(n)$.
Substituting the definition of $a(n)$, this is equivalent to $\nu_2(P_n - 1) \le \lfloor \log_2(P_n) \rfloor$.

This is Conjecture 3.4 in [SA22].
-/
@[category research solved, AMS 11]
theorem oeis_358684_conjecture_0 (n : ℕ) :
    padicValNat 2 (minFac (fermatNumber n) - 1) ≤ 2 ^ n - a n := by
  delta fermatNumber and a
  rw [Nat.sub_sub_self]
  · rw [Nat.log2_eq_log_two]
    apply Nat.le_log_of_pow_le (by decide)
    refine le_trans ?_ <| sub_le _ 1
    -- ported: `Nat.ordProj_le` is now about `factorization`; use `pow_padicValNat_dvd`.
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) pow_padicValNat_dvd
    exact Nat.sub_ne_zero_of_lt (Nat.minFac_prime (by norm_num)).one_lt
  · rw [Nat.log2_eq_log_two]
    have : (2 ^ 2 ^ n) + 1 < 2 ^ ((2 ^ n) + 1) := by
      simp [pow_add, mul_two]
    refine Nat.le_of_lt_succ <| (2).log_lt_of_lt_pow ?_ ?_
    · exact Nat.minFac_pos _|>.ne'
    · exact (Nat.minFac_le (by bound)).trans_lt this

#well_defined_obligations oeis_358684_conjecture_0
attribute [well_defined by
  all_goals have hp := minFac_prime (fermatNumber_ne_one n)
  all_goals first
    | exact fermatNumber_ne_one n
    | exact hp.one_lt.le
    | exact Nat.sub_ne_zero_of_lt hp.one_lt
    | exact Nat.sub_le _ _
  ] oeis_358684_conjecture_0

end OeisA358684
