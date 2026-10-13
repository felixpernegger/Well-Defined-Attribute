import WellDefinedConjectures.NumberTheory.ErdosCopy

/-!
# Open conjectures in number theory: OEIS

15 open conjectures from OEIS, taken from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2424bb4`),
Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
For the changes made, see `WellDefinedConjectures.NumberTheory`. Each conjecture is in its own
section, followed by `#well_defined_obligations`.

This is a copy of `WellDefinedConjectures.NumberTheory.OEIS` in which all problems are tagged and
proven well defined (the tags for Mathlib definitions are in
`WellDefinedConjectures.NumberTheory.ErdosCopy`). Definitions that had to be changed are marked
with `## This was changed`.
-/

set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false

/-! ## 1. Conjectures associated with A109908

Source: [FormalConjectures/OEIS/109908.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/109908.lean).
-/

section Problem1

namespace OeisA109908

/--
$a(n)$ = greatest prime of the form $k(n-k)-1$, or $0$ if no such prime exists.

## This was changed: `Finset.Icc 1 (n / 2)` was replaced by `(Finset.Icc 1 n).filter (2 * · ≤ n)`,
because the floor division `n / 2` is junk for odd `n` with the tags of `MathlibTags`.
-/
@[well_defined for body]
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (2 * · ≤ n))
  |>.image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.sup id

#well_defined_obligations a

well_defined_iff (n : ℕ) : a n if [] := by
  wd_unfold
  simp only [iff_true]
  intro n
  refine ⟨fun _ _ => trivial, fun _ _ h => h, fun x hx => ?_, fun _ _ => trivial⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx
  exact ⟨hx.1.2, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))⟩

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
@[well_defined for body]
def conjecture : Prop :=
  ∀ n > 3, a n > 0

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA109908

end Problem1

/-! ## 2. Conjectures associated with A109909

Source: [FormalConjectures/OEIS/109909.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/109909.lean).
-/

section Problem2

namespace OeisA109909

/--
$a(n)$ is the number of primes of the form $k(n-k)-1$.
This counts the number of distinct prime values in the set $\{k(n-k)-1 | 1 \le k < n\}$.
-/
@[well_defined for body]
def a (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.card

#well_defined_obligations a

well_defined_iff (n : ℕ) : a n if [] := by
  wd_unfold
  simp only [iff_true]
  intro n
  refine ⟨fun _ _ h => h, fun x hx => ?_, fun _ _ => trivial⟩
  rw [Finset.mem_Ico] at hx
  exact ⟨hx.2.le, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))⟩

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
@[well_defined for body]
def conjecture : Prop :=
  ∀ n > 3, a n > 0

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA109909

end Problem2

/-! ## 3. Conjectures associated with A100474

Source: [FormalConjectures/OEIS/100474.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/100474.lean).
-/

section Problem3

namespace OeisA100474

/-- The $n$-th triangular number. -/
@[well_defined for body]
def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

well_defined_iff (n : ℕ) : triangular n if [] := by
  wd_unfold
  simp only [iff_true]
  exact fun n => ⟨even_iff_two_dvd.mp (Nat.even_mul_succ_self n), two_ne_zero⟩

/-- The primary defining sequence `a`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (Finset.Ico (triangular (n + 1) - 1) (triangular (n + 2) - 1)).prod (Nat.nth Nat.Prime) -
      a (n + 1)

#well_defined_obligations a

theorem one_le_triangular (n : ℕ) : 1 ≤ triangular (n + 1) := by
  unfold triangular
  rw [Nat.le_div_iff_mul_le two_pos]
  nlinarith

prove_well_defined a by
  all_goals first
    | exact one_le_triangular _
    -- Evidently true: `a (n + 1)` is at most the product of the previous block of primes, which
    -- is smaller than the product of this block (which has one more prime, and larger primes).
    | sorry

/--
After $a(2) = 5$, is there another prime?
-/
@[well_defined for body]
def conjecture : Prop :=
  ∃ n > 2, (a n).Prime

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA100474

end Problem3

/-! ## 4. Largest odd divisor of $a(n-1) + \textrm{prime}(n)$

Source: [FormalConjectures/OEIS/114216.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/114216.lean).
-/

section Problem4

namespace OeisA114216

/--
The primary defining sequence `a`.
$a(n)$ is the largest odd divisor of $a(n-1) + \textrm{prime}(n)$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 =>
    let pN : ℕ := Nat.nth Nat.Prime n'
    let prevA : ℕ := a n'
    let sumVal : ℕ := prevA + pN
    let nu2 : ℕ := padicValNat 2 sumVal
    sumVal / (2 ^ nu2)

#well_defined_obligations a

prove_well_defined a by
  exact pow_padicValNat_dvd

/--
Is $a(33900)$ the last term equal to $1$?
-/
@[well_defined for body]
def conjecture : Prop :=
  ∀ n > 33900, a n ≠ 1

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA114216

end Problem4

/-! ## 5. Conjectures associated with A100800

Source: [FormalConjectures/OEIS/100800.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/100800.lean).
-/

section Problem5

namespace OeisA100800

open Nat Function

/-- The sum of the decimal digits of a natural number. -/
@[well_defined for body]
def sumDigits (n : ℕ) : ℕ := ((10).digits n).sum

well_defined_iff (n : ℕ) : sumDigits n if []

/-- The function $f(n) = n + \text{sum of the digits of } n$. -/
@[well_defined for body]
def f (n : ℕ) : ℕ := n + sumDigits n

well_defined_iff (n : ℕ) : f n if []

open Classical in
/--
a n is the first iteration of $f(n) = n + \text{sum of the digits of } n$ that is a multiple of $n$.
$a(n) = 0$ if no such number exists.
-/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ :=
  -- P(k) holds if the (k+1)-th iteration of f is a multiple of n.
  -- k=0 corresponds to the first iteration, f(n).
  let P (k : ℕ) : Prop := n ∣ Nat.iterate f (k + 1) n

  -- We use the noncomputable definition of finding the minimum index if it exists,
  -- or returning 0 otherwise, using the standard classical definition pattern.
  dite (∃ k, P k)
    (fun h_exists =>
      let k₀ : ℕ := Nat.find h_exists
      Nat.iterate f (k₀ + 1) n)
    (fun _ => 0)

#well_defined_obligations a

well_defined_iff (n : ℕ) : a n if []

/-- A100800 Conjecture: No term is zero. -/
@[well_defined for body]
def conjecture : Prop :=
  ∀ (n : ℕ), n ≠ 0 → a n ≠ 0

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA100800

end Problem5

/-! ## 6. Numbers $n$ such that $n^2 + \pi(n)$ is prime

Source: [FormalConjectures/OEIS/228828.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/228828.lean).
-/

section Problem6

namespace OeisA228828

open scoped Nat.Prime

/--
Numbers $n$ such that $n^2 + \pi(n)$ is prime.
-/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ := n.nth (fun n => (n ^ 2 + π n).Prime)

#well_defined_obligations a

/--
Conjecture: the sequence A228828 is infinite.

## This was changed: the set `{n | (n ^ 2 + π n).Prime}` is used instead of `{a n | n}`. Before,
`a n` was used for all `n`, which is only well defined if the sequence is infinite (otherwise
`Nat.nth` gives the junk value `0`, and only because of this the old statement was correct).
-/
@[well_defined for body]
def conjecture : Prop :=
  {n : ℕ | (n ^ 2 + π n).Prime}.Infinite

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA228828

end Problem6

/-! ## 7. Cuban Primes

Source: [FormalConjectures/OEIS/2407.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/2407.lean).
-/

section Problem7

namespace OeisA2407

/-- A natural number is in A002407 when it is prime and is the difference of two consecutive
positive cubes. The addition equality avoids truncated subtraction in `ℕ`. -/
@[well_defined for body]
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k > 0, p + k ^ 3 = (k + 1) ^ 3

well_defined_iff (p : ℕ) : A p if []

/--
This sequence is believed to be infinite.
-/
@[well_defined for body]
def conjecture : Prop :=
  {p : ℕ | A p}.Infinite

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA2407

end Problem7

/-! ## 8. Tug of war score between prime gap increases and decreases

Source: [FormalConjectures/OEIS/92243.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/92243.lean).
-/

section Problem8

namespace OeisA92243

/-- The $n$-th prime gap $g(n) = p_n - p_{n-1}$ for $n \ge 1$,
where $p_i$ is the $i$-th prime (0-indexed). -/
@[well_defined for body]
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

#well_defined_obligations primeGap

well_defined_iff (n : ℕ) : primeGap n if n ≠ 0 := by
  wd_unfold
  intro n
  simp only [encard_setOf_nat_prime, ENat.natCast_lt_top, true_and]
  refine ⟨fun h => by omega, fun h => ⟨by omega, ?_⟩⟩
  exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

/-- Score at stage $n$ in "tug of war" between prime gap increases vs. prime gap decreases. -/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℤ :=
  if n ≤ 1 then 0
  else
    ∑ k ∈ Finset.Icc 2 n,
      ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign

#well_defined_obligations a

well_defined_iff (n : ℕ) : a n if []

/--
Is the score $a(n) > 0$ for some $n > 250000$?-/
@[well_defined for body]
def conjecture1 : Prop :=
  ∃ n > 250000, a n > 0

#well_defined_obligations conjecture1

well_defined_iff : conjecture1 if []

prove_well_defined conjecture1

end OeisA92243

end Problem8

/-! ## 9. Conjectures associated with A101779

Source: [FormalConjectures/OEIS/101779.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/101779.lean).
-/

section Problem9

namespace OeisA101779

open Nat Set

open scoped Nat.Prime

/--
A101779: `Ak n k` is true if for all $i$ from $1$ to $n$, $i \cdot k + (i - 1)$ is prime.
-/
@[well_defined for body]
def Ak (n k : ℕ) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → i ≤ n → (i * k + (i - 1)).Prime

well_defined_iff (n k : ℕ) : Ak n k if []

/--
The primary defining sequence `a`.
$a(n)$ is the least $k$ such that all of $k, 2k+1, 3k+2, \ldots, nk+n-1$ are primes,
or $0$ if no such $k$ is found.
-/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ :=
  sInf { k : ℕ | Ak n k }

#well_defined_obligations a

well_defined_iff (n : ℕ) : a n if ∃ k, Ak n k := by
  wd_unfold
  intro n
  exact ⟨fun h => h.1, fun h => ⟨h, OrderBot.bddBelow _⟩⟩

/--
It is conjectured k always exists.
-/
@[well_defined for body]
def conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∃ k : ℕ, Ak n k

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA101779

end Problem9

/-! ## 10. Number of prime powers strictly between $n$-th prime and $(n+1)$-th prime

Source: [FormalConjectures/OEIS/80101.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/80101.lean).
-/

section Problem10

namespace OeisA80101

open Finset

/-- Number of prime powers strictly between the $n$-th prime and the $(n+1)$-th prime. -/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let pn := Nat.nth Nat.Prime (n - 1)
    let pn1 := Nat.nth Nat.Prime n
    ((Ioo pn pn1).filter IsPrimePow).card

#well_defined_obligations a

well_defined_iff (n : ℕ) : a n if [] := by
  wd_unfold
  simp only [encard_setOf_nat_prime, ENat.natCast_lt_top, implies_true, and_true, iff_true]
  intro n h
  omega

/--
It is conjectured that $a(n) \le 2$ for all $n$.-/
@[well_defined for body]
def conjecture : Prop :=
  ∀ (n : ℕ),
    a n ≤ 2

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA80101

end Problem10

/-! ## 11. Recurrence with bitwise XOR

Source: [FormalConjectures/OEIS/182510.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/182510.lean).
-/

section Problem11

namespace OeisA182510

/-- Defining recurrence for $a(n)$. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.xor (a (n + 1)) (n + 2 : ℤ) - a n

prove_well_defined a

/--
Conjecture: the sequence contains 8 zeros.

## This was changed: `Set.encard` is used instead of `Set.ncard`. Before, `Set.ncard` was used
without knowing that the set is finite (this does not change the statement, since `ncard` of an
infinite set is `0 ≠ 8`).
-/
@[well_defined for body]
def conjecture1 : Prop :=
  Set.encard {n : ℕ | a n = 0} = 8

#well_defined_obligations conjecture1

well_defined_iff : conjecture1 if []

prove_well_defined conjecture1

end OeisA182510

end Problem11

/-! ## 12. Chua's Euclidean prime sequence

Source: [FormalConjectures/OEIS/167604.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/167604.lean).
-/

section Problem12

namespace OeisA167604

/-- The least prime occurring among the sums $d + n / d$ for divisors $d$ of $n$.

Taking the least prime factor of the product gives the same minimum and makes the definition
directly executable. -/
@[well_defined for body]
def next (n : ℕ) : ℕ :=
  Nat.minFac (∏ d ∈ n.divisors, (d + n / d))

#well_defined_obligations next

well_defined_iff (n : ℕ) : next n if n ≠ 0 := by
  wd_unfold
  intro n
  refine ⟨fun h => h.1, fun hn => ⟨hn, fun x hx =>
    ⟨Nat.dvd_of_mem_divisors hx, (Nat.pos_of_mem_divisors hx).ne'⟩, ?_⟩⟩
  -- The factor for `d = 1` is `n + 1 ≥ 2`.
  have hpos (d : ℕ) (hd : d ∈ n.divisors) : 0 < d + n / d :=
    Nat.add_pos_left (Nat.pos_of_mem_divisors hd) _
  have := Nat.le_of_dvd (Finset.prod_pos hpos)
    (Finset.dvd_prod_of_mem (fun d => d + n / d) (Nat.one_mem_divisors.mpr hn))
  simp only [Nat.div_one] at this
  omega

/-- Product of the first $n$ terms of Chua's sequence. -/
def product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)

theorem product_pos (n : ℕ) : 0 < product n := by
  induction n with
  | zero => simp [product]
  | succ n ih => simpa [product] using ⟨ih, Nat.minFac_pos _⟩

prove_well_defined product by
  exact (product_pos _).ne'

/-- Chua's sequence, extended by $a(0) = 1$. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)

prove_well_defined a by
  exact (product_pos _).ne'

/-- Does Chua's sequence contain every prime? -/
@[well_defined for body]
def conjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA167604

end Problem12

/-! ## 13. Numbers $n$ such that $\phi(n) = \phi(n + \phi(n))$

Source: [FormalConjectures/OEIS/108569.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/108569.lean).
-/

section Problem13

namespace OeisA108569

open scoped Nat

/-- The predicate defining whether $k$ belongs to the sequence. -/
@[well_defined for body]
def A (k : ℕ) : Prop := 0 < k ∧ φ k = φ (k + φ k)

well_defined_iff (k : ℕ) : A k if []

/--
The primary defining sequence `a`.
`a n` is the $(n+1)$-th positive integer $k$ such that $\phi(k) = \phi(k + \phi(k))$.
-/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ :=
  n.nth A

#well_defined_obligations a

/-- The powers `2 ^ (j + 2)` are in `A`. -/
theorem infinite_A : {k | A k}.Infinite := by
  have hmem (j : ℕ) : A (2 ^ (j + 2)) := by
    refine ⟨by positivity, ?_⟩
    have h1 : φ (2 ^ (j + 2)) = 2 ^ (j + 1) := by
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      ring
    have h2 : φ (2 ^ (j + 1)) = 2 ^ j := by
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      ring
    rw [h1, show 2 ^ (j + 2) + 2 ^ (j + 1) = 3 * 2 ^ (j + 1) by ring,
      Nat.totient_mul (Nat.Coprime.pow_right _ (by norm_num)), h2,
      Nat.totient_prime Nat.prime_three]
    ring
  exact Set.infinite_of_injective_forall_mem
    (fun i j h => by simpa using Nat.pow_right_injective le_rfl h) hmem

well_defined_iff (n : ℕ) : a n if [] := by
  wd_unfold
  simp [Set.encard_eq_top_iff.mpr infinite_A]

/-- Conjecture: Except for the first term all terms are even. -/
@[well_defined for body]
def conjecture : Prop :=
  ∀ n, 0 < n → Even (a n)

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA108569

end Problem13

/-! ## 14. Home primes (OEIS A037274)

Source: [FormalConjectures/OEIS/37274.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/37274.lean).
-/

section Problem14

namespace OeisA37274

/-- The number of decimal digits of a natural number, counting zero as one digit. -/
@[well_defined for body]
def decimalDigitCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else (Nat.digits 10 n).length

well_defined_iff (n : ℕ) : decimalDigitCount n if []

/-- Append the decimal digits of `b` to those of `a`. -/
@[well_defined for body]
def decimalAppend (a b : ℕ) : ℕ :=
  a * 10 ^ decimalDigitCount b + b

well_defined_iff (a b : ℕ) : decimalAppend a b if []

/-- Concatenate the prime factors of `n` in nondecreasing order, retaining multiplicity. -/
@[well_defined for body]
def primeFactorSplice (n : ℕ) : ℕ :=
  n.primeFactorsList.foldl decimalAppend 0

well_defined_iff (n : ℕ) : primeFactorSplice n if n ≠ 0

/-- A starting value reaches a prime after finitely many prime-factor splicing steps. -/
@[well_defined for body]
def ReachesPrime (n : ℕ) : Prop :=
  ∃ k : ℕ, ((primeFactorSplice^[k]) n).Prime

#well_defined_obligations ReachesPrime

theorem two_le_foldl (l : List ℕ) (hl : l ≠ []) (h2 : ∀ x ∈ l, 2 ≤ x) (acc : ℕ) :
    2 ≤ l.foldl decimalAppend acc := by
  induction l generalizing acc with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases eq_or_ne xs [] with rfl | hxs
    · have := h2 x (by simp)
      simp only [List.foldl_nil, decimalAppend]
      omega
    · exact ih hxs (fun y hy => h2 y (by simp [hy])) _

theorem two_le_iterate {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 2 ≤ primeFactorSplice^[i] n := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine two_le_foldl _ ?_ (fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le) 0
    rw [ne_eq, Nat.primeFactorsList_eq_nil]
    omega

well_defined_iff (n : ℕ) : ReachesPrime n if 2 ≤ n := by
  wd_unfold
  intro n
  constructor
  · intro h
    by_contra hn
    interval_cases n
    · exact (h.2 1 0 one_pos).2 rfl
    · exact (h.2 2 1 one_lt_two).2 (by simp [rawIterate, primeFactorSplice])
  · intro hn
    refine ⟨id, fun k i _ => ⟨fun y hy => absurd hy (Set.notMem_empty y), ?_⟩⟩
    have := two_le_iterate hn i
    simp only [rawIterate]
    omega

/-- Every integer at least two reaches a home prime. -/
@[well_defined for body]
def home_prime_conjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ReachesPrime n

#well_defined_obligations home_prime_conjecture

well_defined_iff : home_prime_conjecture if []

prove_well_defined home_prime_conjecture

end OeisA37274

end Problem14

/-! ## 15. Conjectures associated with A109845

Source: [FormalConjectures/OEIS/109845.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/109845.lean).
-/

section Problem15

namespace OeisA109845

/--
$a(1) = 2$; $a(2n)$ = lcm of all previous terms + 1; $a(2n+1)$ = lcm of all previous terms - 1.
The sequence is correctly generated by the recurrence relation $a(1)=2$, $a(2)=3$,
and for $n \ge 3$:
$$a(n) = a(n-1)^2 + (-1)^n a(n-1) + (-1)^n.$$
We use $0$-based indexing here, so $a(n)$ corresponds to the OEIS sequence $a(n+1)$.
-/
def a : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | n + 2 =>
    let prev := a (n + 1)
    if n % 2 = 0 then
      prev * prev - (prev + 1)
    else
      prev * prev + prev + 1

#well_defined_obligations a

theorem three_le_a (n : ℕ) : 3 ≤ a (n + 1) := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, a]
    have := Nat.mul_le_mul_right (a (n + 1)) ih
    split_ifs <;> omega

prove_well_defined a by
  have := three_le_a n
  nlinarith

/--
Conjecture: There are infinitely many primes in this sequence.
-/
@[well_defined for body]
def conjecture : Prop :=
  Set.Infinite {n : ℕ | (a n).Prime}

#well_defined_obligations conjecture

well_defined_iff : conjecture if []

prove_well_defined conjecture

end OeisA109845

end Problem15
