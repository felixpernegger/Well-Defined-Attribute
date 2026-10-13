import WellDefinedConjectures.NumberTheory.ErdosCopy

/-!
# Open conjectures in number theory: Wikipedia

15 open conjectures from Wikipedia, taken from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2424bb4`),
Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
For the changes made, see `WellDefinedConjectures.NumberTheory`. Each conjecture is in its own
section, followed by `#well_defined_obligations`.

This is a copy of `WellDefinedConjectures.NumberTheory.Wikipedia` in which all problems are tagged
and proven well defined (the tags for Mathlib definitions are in
`WellDefinedConjectures.NumberTheory.ErdosCopy`). Definitions that had to be changed are marked
with `## This was changed`.
-/

set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false

/-! ## 1. (m,k)-perfect numbers

Source: [FormalConjectures/Wikipedia/Superperfectnumbers.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Superperfectnumbers.lean).
-/

section Problem1

open ArithmeticFunction.sigma

namespace Superperfect

/--
A positive integer $n$ is $(m,k)$-perfect if $\sigma^m(n) = kn$ where $\sigma^m$ is the $m$-th iterate of $σ$.
-/
@[well_defined for body]
def PerfectFor (n m k : ℕ) : Prop := 0 < n ∧ Nat.iterate (fun x => σ 1 x) m n = k * n

#well_defined_obligations PerfectFor

theorem iterate_sigma_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < (fun x => σ 1 x)^[i] n := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ArithmeticFunction.sigma_pos 1 _ ih.ne'

well_defined_iff (n m k : ℕ) : PerfectFor n m k if [] := by
  wd_unfold
  intro n m _
  simp only [iff_true]
  exact ⟨id, fun hn i _ => ⟨fun y hy => absurd hy (Set.notMem_empty y),
    (iterate_sigma_pos hn i).ne'⟩⟩

/-- There does not exist a $(2,5)$-perfect number -/
@[well_defined for body]
def twoFivePerfect : Prop :=
  ¬ ∃ n, PerfectFor n 2 5

#well_defined_obligations twoFivePerfect

well_defined_iff : twoFivePerfect if []

prove_well_defined twoFivePerfect

end Superperfect

end Problem1

/-! ## 2. Hall's conjecture

Source: [FormalConjectures/Wikipedia/Hall.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Hall.lean).
-/

section Problem2

open Real

namespace Hall

@[well_defined for body]
def HallIneq (C : ℝ) (e : ℝ) : Prop :=
  ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |y ^ 2 - x ^ 3| > C * (|x| : ℝ) ^ e

#well_defined_obligations HallIneq

well_defined_iff (C e : ℝ) : HallIneq C e if 0 ≤ e := by
  wd_unfold
  intro _ e
  exact ⟨fun h => h.2 0 1 (by norm_num) (by simp),
    fun h => ⟨fun _ _ _ => abs_nonneg _, fun _ _ _ _ => h⟩⟩

@[well_defined for body]
def HallConjectureExp (e : ℝ) : Prop := ∃ C : ℝ, C > 0 ∧ HallIneq C e

well_defined_iff (e : ℝ) : HallConjectureExp e if 0 ≤ e

/--
Original Hall's conjecture with exponent $1/2$.
-/
@[well_defined for body]
def hall_conjecture : Prop :=
  HallConjectureExp 2⁻¹

#well_defined_obligations hall_conjecture

well_defined_iff : hall_conjecture if []

prove_well_defined hall_conjecture

end Hall

end Problem2

/-! ## 3. Open questions about Fermat numbers

Source: [FormalConjectures/Wikipedia/Fermat.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Fermat.lean).
-/

section Problem3

namespace Fermat

/--
Are Fermat numbers composite for all `n > 4`?
-/
@[well_defined for body]
def fermat_number_are_composite : Prop :=
  ∀ n > 4, ¬Prime n.fermatNumber

#well_defined_obligations fermat_number_are_composite

well_defined_iff : fermat_number_are_composite if []

prove_well_defined fermat_number_are_composite

end Fermat

end Problem3

/-! ## 4. Quasiperfect Numbers

Source: [FormalConjectures/Wikipedia/QuasiperfectNumbers.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/QuasiperfectNumbers.lean).
-/

section Problem4

namespace QuasiperfectNumbers

open Nat

open scoped ArithmeticFunction.sigma

/--
A number is quasiperfect if the sum of its divisors is equal to $2n + 1$.

## This was changed: `0 < n` was added. Before, `σ 1 0` was used (this does not change the
predicate, since `σ 1 0 = 0 ≠ 1`).
-/
@[well_defined for body]
def Quasiperfect (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * n + 1

well_defined_iff (n : ℕ) : Quasiperfect n if []

/--
**Quasiperfect Numbers Conjecture.**
Do quasiperfect numbers exist?
-/
@[well_defined for body]
def exists_quasiperfect : Prop :=
  ∃ n, Quasiperfect n

#well_defined_obligations exists_quasiperfect

well_defined_iff : exists_quasiperfect if []

prove_well_defined exists_quasiperfect

end QuasiperfectNumbers

end Problem4

/-! ## 5. Wilson primes

Source: [FormalConjectures/Wikipedia/WilsonPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/WilsonPrime.lean).
-/

section Problem5

namespace WilsonPrime

/-- A Wilson prime is a prime $p$ such that $p^2 \mid (p-1)!+1$. -/
@[well_defined for body]
def IsWilsonPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ^ 2 ∣ (p - 1).factorial + 1

well_defined_iff (p : ℕ) : IsWilsonPrime p if [] := by
  wd_unfold
  simp only [iff_true]
  exact fun p hp => hp.one_le

/-- There are infinitely many Wilson primes. -/
@[well_defined for body]
def infinitely_many_wilson_primes : Prop :=
  Set.Infinite {p : ℕ | IsWilsonPrime p}

#well_defined_obligations infinitely_many_wilson_primes

well_defined_iff : infinitely_many_wilson_primes if []

prove_well_defined infinitely_many_wilson_primes

end WilsonPrime

end Problem5

/-! ## 6. Pierpont primes

Source: [FormalConjectures/Wikipedia/PierpontPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PierpontPrime.lean).
-/

section Problem6

namespace PierpontPrime

/-- A Pierpont prime is a prime of the form $2^a3^b + 1$. -/
@[well_defined for body]
def IsPierpontPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b : ℕ, p = 2 ^ a * 3 ^ b + 1

well_defined_iff (p : ℕ) : IsPierpontPrime p if []

/-- There are infinitely many Pierpont primes. -/
@[well_defined for body]
def infinitely_many_pierpont_primes : Prop :=
  Set.Infinite {p : ℕ | IsPierpontPrime p}

#well_defined_obligations infinitely_many_pierpont_primes

well_defined_iff : infinitely_many_pierpont_primes if []

prove_well_defined infinitely_many_pierpont_primes

end PierpontPrime

end Problem6

/-! ## 7. Twin prime conjecture

Source: [FormalConjectures/Wikipedia/TwinPrimes.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/TwinPrimes.lean).
-/

section Problem7

namespace TwinPrimes

/--
Are there infinitely many primes p such that p + 2 is prime?
-/
@[well_defined for body]
def twin_primes : Prop :=
  {p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite

#well_defined_obligations twin_primes

well_defined_iff : twin_primes if []

prove_well_defined twin_primes

end TwinPrimes

end Problem7

/-! ## 8. Factorial primes

Source: [FormalConjectures/Wikipedia/FactorialPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FactorialPrime.lean).
-/

section Problem8

namespace FactorialPrime

/-- A factorial prime is a prime one above or one below a factorial. -/
@[well_defined for body]
def IsFactorialPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = n.factorial + 1 ∨ n.factorial = p + 1

well_defined_iff (p : ℕ) : IsFactorialPrime p if []

/-- There are infinitely many factorial primes. -/
@[well_defined for body]
def infinitely_many_factorial_primes : Prop :=
  Set.Infinite {p : ℕ | IsFactorialPrime p}

#well_defined_obligations infinitely_many_factorial_primes

well_defined_iff : infinitely_many_factorial_primes if []

prove_well_defined infinitely_many_factorial_primes

end FactorialPrime

end Problem8

/-! ## 9. Euclid Numbers conjecture

Source: [FormalConjectures/Wikipedia/Euclid.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Euclid.lean).
-/

section Problem9

namespace EuclidNumbers

/--
The n-th Euclid number is the product of the first n prime numbers plus one.
-/
@[well_defined for body]
noncomputable def Euclid (n : ℕ) : ℕ := 1 + ∏ i ∈ Finset.range n, i.nth Nat.Prime

well_defined_iff (n : ℕ) : Euclid n if [] := by
  wd_unfold
  simp [encard_setOf_nat_prime]

/--
It is not known whether there is an infinite number of prime Euclid numbers.
-/
@[well_defined for body]
def infinite_prime_euclid_numbers : Prop :=
  {n | (Euclid n).Prime}.Infinite

#well_defined_obligations infinite_prime_euclid_numbers

well_defined_iff : infinite_prime_euclid_numbers if []

prove_well_defined infinite_prime_euclid_numbers

end EuclidNumbers

end Problem9

/-! ## 10. Goldbach's conjecture

Source: [FormalConjectures/Wikipedia/GoldbachConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/GoldbachConjecture.lean).
-/

section Problem10

namespace GoldbachConjecture

/--
Can every even integer greater than 2 be written as the sum of two primes?
-/
@[well_defined for body]
def goldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q

#well_defined_obligations goldbach

well_defined_iff : goldbach if []

prove_well_defined goldbach

end GoldbachConjecture

namespace TernaryGoldbachConjecture

end TernaryGoldbachConjecture

end Problem10

/-! ## 11. The Erdős–Moser equation

Source: [FormalConjectures/Wikipedia/ErdosMoser.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ErdosMoser.lean).
-/

section Problem11

namespace ErdosMoser

/-- The power sum $S_k(m)=\sum_{i=1}^{m-1} i^k$. -/
@[well_defined for body]
def powerSum (k m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 m, i ^ k

well_defined_iff (k m : ℕ) : powerSum k m if []

/-- The only positive solution of $S_k(m)=m^k$ is $(k,m)=(1,3)$. -/
@[well_defined for body]
def erdos_moser_conjecture : Prop :=
  ∀ k m : ℕ, 0 < k → 0 < m → powerSum k m = m ^ k → k = 1 ∧ m = 3

#well_defined_obligations erdos_moser_conjecture

well_defined_iff : erdos_moser_conjecture if []

prove_well_defined erdos_moser_conjecture

end ErdosMoser

end Problem11

/-! ## 12. Legendre's conjecture

Source: [FormalConjectures/Wikipedia/LegendreConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/LegendreConjecture.lean).
-/

section Problem12

open Filter

namespace LegendreConjecture

/--
Does there always exist at least one prime between consecutive perfect squares?
-/
@[well_defined for body]
def legendre_conjecture : Prop :=
  ∀ n ≥ 1, ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

#well_defined_obligations legendre_conjecture

well_defined_iff : legendre_conjecture if []

prove_well_defined legendre_conjecture

end LegendreConjecture

end Problem12

/-! ## 13. FormalConjectures/Wikipedia/WoodalPrimes.lean

Source: [FormalConjectures/Wikipedia/WoodalPrimes.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/WoodalPrimes.lean).
-/

section Problem13

namespace WoodallPrimes

/-- There are infinitely many prime numbers of the form `k * 2 ^ k - 1` for `k > 1`. -/
@[well_defined for body]
def infinitely_many_woodall_primes : Prop :=
  {k : ℕ | 1 < k ∧ (k * 2 ^ k - 1).Prime}.Infinite

#well_defined_obligations infinitely_many_woodall_primes

well_defined_iff : infinitely_many_woodall_primes if [] := by
  wd_unfold
  simp only [iff_true]
  exact fun k _ => Nat.one_le_iff_ne_zero.mpr (by positivity)

prove_well_defined infinitely_many_woodall_primes

end WoodallPrimes

end Problem13

/-! ## 14. Lehmer's totient problem

Source: [FormalConjectures/Wikipedia/LehmerTotient.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/LehmerTotient.lean).
-/

section Problem14

namespace LehmerTotient

/--
Does there exist a composite number $n > 1$ such that Euler’s totient function
$\varphi(n)$ divides $n - 1$?
-/
@[well_defined for body]
def lehmer_totient : Prop :=
  ∃ n > 1, ¬Prime n ∧ Nat.totient n ∣ n - 1

#well_defined_obligations lehmer_totient

well_defined_iff : lehmer_totient if []

prove_well_defined lehmer_totient

end LehmerTotient

end Problem14

/-! ## 15. Gilbreath's conjecture

Source: [FormalConjectures/Wikipedia/Gilbreath.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Gilbreath.lean).
-/

section Problem15

namespace Gilbreath

/--
**Gilbreath's nth difference**, $d^n$
Let $d^0(n) = p_n$ and $d^k(n) = |d^{k-1}(n+1) - d^{k-1}(n)|$
-/
noncomputable def d : ℕ → (ℕ → ℕ)
  | 0 => fun n ↦ n.nth Nat.Prime
  | k + 1 => fun n ↦ Int.natAbs (d k (n + 1) - d k n)

prove_well_defined d

open Gilbreath

/--
**Gilbreath's conjecture**
Gilbreath's conjecture states that every term in the sequence $d^k_0$ for $k > 0$ is equal to 1.
-/
@[well_defined for body]
def gilbreath_conjecture : Prop :=
  ∀ (k : ℕ+),
    d k 0 = 1

#well_defined_obligations gilbreath_conjecture

well_defined_iff : gilbreath_conjecture if []

prove_well_defined gilbreath_conjecture

end Gilbreath

end Problem15
