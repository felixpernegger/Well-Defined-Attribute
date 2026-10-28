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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/37274.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Home primes (OEIS A037274)

Starting from an integer $n\geq 2$, list its prime factors in nondecreasing order with
multiplicity, concatenate their decimal representations, and repeat. The home-prime conjecture
says that this process always reaches a prime.

For example,

$$25 \longmapsto 55 \longmapsto 511 \longmapsto 773.$$

*References:*
* [OEIS A037274](https://oeis.org/A037274)
* M. Herman and J. Schiffman, *Investigating home primes and their families*,
  Mathematics Teacher 107 (2014), 606–614
-/

/-! Mirrored from `FormalConjectures/OEIS/37274.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA37274

/-- The number of decimal digits of a natural number, counting zero as one digit. -/
@[well_defined if [¬n = (0 : ℕ) → (2 : ℕ) ≤ (10 : ℕ)]
  by all_goals try wd_conds]
def decimalDigitCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else (Nat.digits 10 n).length

/-- Append the decimal digits of `b` to those of `a`. -/
@[well_defined if [well_defined% (OeisA37274.decimalDigitCount b)]
  by all_goals try wd_conds]
def decimalAppend (a b : ℕ) : ℕ :=
  a * 10 ^ decimalDigitCount b + b

/-- Concatenate the prime factors of `n` in nondecreasing order, retaining multiplicity. -/
@[well_defined if [n ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def primeFactorSplice (n : ℕ) : ℕ :=
  n.primeFactorsList.foldl decimalAppend 0

/-- Prime-factor splicing maps numbers `≥ 2` to numbers `≥ 2`: the last prime factor is appended
last. -/
theorem two_le_primeFactorSplice {n : ℕ} (hn : 2 ≤ n) : 2 ≤ primeFactorSplice n := by
  have hne : n.primeFactorsList ≠ [] := by
    rw [ne_eq, Nat.primeFactorsList_eq_nil]
    omega
  unfold primeFactorSplice
  rw [← List.dropLast_append_getLast hne, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, decimalAppend]
  exact le_add_left (Nat.prime_of_mem_primeFactorsList (List.getLast_mem hne)).two_le

/-- Every iterate of prime-factor splicing from `n ≥ 2` is `≥ 2`. -/
theorem two_le_iterate_primeFactorSplice {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    2 ≤ primeFactorSplice^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih => rw [Function.iterate_succ_apply']; exact two_le_primeFactorSplice ih

/-- A starting value reaches a prime after finitely many prime-factor splicing steps. -/
@[well_defined if [∀ (k i : ℕ), i < k → (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → well_defined% (OeisA37274.primeFactorSplice y)) ∧ well_defined% (OeisA37274.primeFactorSplice (WellDefined.rawIterate OeisA37274.primeFactorSplice i n))]
  by all_goals try wd_conds]
def ReachesPrime (n : ℕ) : Prop :=
  ∃ k : ℕ, ((primeFactorSplice^[k]) n).Prime

/-- Every integer at least two reaches a home prime. -/
@[category research open, AMS 11]
theorem home_prime_conjecture : ∀ n : ℕ, 2 ≤ n → ReachesPrime n := by
  sorry

#well_defined_obligations home_prime_conjecture
attribute [well_defined by
  -- `primeFactorsList` is only applied to iterates of `n ≥ 2`, which are `≥ 2`.
  wd_split
  all_goals first
    | (norm_num at *; done)
    | exact (Nat.lt_of_lt_of_le two_pos (two_le_iterate_primeFactorSplice ‹2 ≤ _› _)).ne'
  ] home_prime_conjecture

/-- The first step in the trajectory from $25$ is $25\mapsto55$. -/
@[category test, AMS 11]
theorem primeFactorSplice_25 : primeFactorSplice 25 = 55 := by
  norm_num [primeFactorSplice, decimalAppend, decimalDigitCount, Nat.primeFactorsList]

/-- The second step in the trajectory from $25$ is $55\mapsto511$. -/
@[category test, AMS 11]
theorem primeFactorSplice_55 : primeFactorSplice 55 = 511 := by
  norm_num [primeFactorSplice, decimalAppend, decimalDigitCount, Nat.primeFactorsList]

/-- The third step in the trajectory from $25$ is $511\mapsto773$. -/
@[category test, AMS 11]
theorem primeFactorSplice_511 : primeFactorSplice 511 = 773 := by
  norm_num [primeFactorSplice, decimalAppend, decimalDigitCount, Nat.primeFactorsList]

/-- A prime is a fixed point of prime-factor splicing. -/
@[category test, AMS 11]
theorem primeFactorSplice_prime {p : ℕ} (hp : p.Prime) : primeFactorSplice p = p := by
  simp [primeFactorSplice, Nat.primeFactorsList_prime hp, decimalAppend]

/-- The trajectory from $25$ reaches the prime $773$ after three steps. -/
@[category test, AMS 11]
theorem reachesPrime_25 : ReachesPrime 25 := by
  refine ⟨3, ?_⟩
  norm_num [Function.iterate_succ_apply, primeFactorSplice, decimalAppend, decimalDigitCount,
    Nat.primeFactorsList]

end OeisA37274
