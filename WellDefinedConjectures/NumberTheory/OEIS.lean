import WellDefinedConjectures.MathlibTags

/-!
# Open conjectures in number theory: OEIS

15 open conjectures from OEIS, taken from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2424bb4`),
Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
For the changes made, see `WellDefinedConjectures.NumberTheory`. Each conjecture is in its own
section, followed by `#well_defined_obligations`.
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
-/
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.sup id

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
def conjecture : Prop :=
  ∀ n > 3, a n > 0

#well_defined_obligations conjecture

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
def a (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.card

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
def conjecture : Prop :=
  ∀ n > 3, a n > 0

#well_defined_obligations conjecture

end OeisA109909

end Problem2

/-! ## 3. Conjectures associated with A100474

Source: [FormalConjectures/OEIS/100474.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/100474.lean).
-/

section Problem3

namespace OeisA100474

/-- The $n$-th triangular number. -/
def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The primary defining sequence `a`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (Finset.Ico (triangular (n + 1) - 1) (triangular (n + 2) - 1)).prod (Nat.nth Nat.Prime) -
      a (n + 1)

/--
After $a(2) = 5$, is there another prime?
-/
def conjecture : Prop :=
  ∃ n > 2, (a n).Prime

#well_defined_obligations conjecture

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

/--
Is $a(33900)$ the last term equal to $1$?
-/
def conjecture : Prop :=
  ∀ n > 33900, a n ≠ 1

#well_defined_obligations conjecture

end OeisA114216

end Problem4

/-! ## 5. Conjectures associated with A100800

Source: [FormalConjectures/OEIS/100800.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/100800.lean).
-/

section Problem5

namespace OeisA100800

open Nat Function

/-- The sum of the decimal digits of a natural number. -/
def sumDigits (n : ℕ) : ℕ := ((10).digits n).sum

/-- The function $f(n) = n + \text{sum of the digits of } n$. -/
def f (n : ℕ) : ℕ := n + sumDigits n

open Classical in
/--
a n is the first iteration of $f(n) = n + \text{sum of the digits of } n$ that is a multiple of $n$.
$a(n) = 0$ if no such number exists.
-/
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

/-- A100800 Conjecture: No term is zero. -/
def conjecture : Prop :=
  ∀ (n : ℕ), n ≠ 0 → a n ≠ 0

#well_defined_obligations conjecture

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
noncomputable def a (n : ℕ) : ℕ := n.nth (fun n => (n ^ 2 + π n).Prime)

/--
Conjecture: the sequence A228828 is infinite.
-/
def conjecture : Prop :=
  {a n | n}.Infinite

#well_defined_obligations conjecture

end OeisA228828

end Problem6

/-! ## 7. Cuban Primes

Source: [FormalConjectures/OEIS/2407.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/2407.lean).
-/

section Problem7

namespace OeisA2407

/-- A natural number is in A002407 when it is prime and is the difference of two consecutive
positive cubes. The addition equality avoids truncated subtraction in `ℕ`. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k > 0, p + k ^ 3 = (k + 1) ^ 3

/--
This sequence is believed to be infinite.
-/
def conjecture : Prop :=
  {p : ℕ | A p}.Infinite

#well_defined_obligations conjecture

end OeisA2407

end Problem7

/-! ## 8. Tug of war score between prime gap increases and decreases

Source: [FormalConjectures/OEIS/92243.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/92243.lean).
-/

section Problem8

namespace OeisA92243

/-- The $n$-th prime gap $g(n) = p_n - p_{n-1}$ for $n \ge 1$,
where $p_i$ is the $i$-th prime (0-indexed). -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

/-- Score at stage $n$ in "tug of war" between prime gap increases vs. prime gap decreases. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n ≤ 1 then 0
  else
    ∑ k ∈ Finset.Icc 2 n,
      ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign

/--
Is the score $a(n) > 0$ for some $n > 250000$?-/
def conjecture1 : Prop :=
  ∃ n > 250000, a n > 0

#well_defined_obligations conjecture1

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
def Ak (n k : ℕ) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → i ≤ n → (i * k + (i - 1)).Prime

/--
The primary defining sequence `a`.
$a(n)$ is the least $k$ such that all of $k, 2k+1, 3k+2, \ldots, nk+n-1$ are primes,
or $0$ if no such $k$ is found.
-/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { k : ℕ | Ak n k }

/--
It is conjectured k always exists.
-/
def conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∃ k : ℕ, Ak n k

#well_defined_obligations conjecture

end OeisA101779

end Problem9

/-! ## 10. Number of prime powers strictly between $n$-th prime and $(n+1)$-th prime

Source: [FormalConjectures/OEIS/80101.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/80101.lean).
-/

section Problem10

namespace OeisA80101

open Finset

/-- Number of prime powers strictly between the $n$-th prime and the $(n+1)$-th prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let pn := Nat.nth Nat.Prime (n - 1)
    let pn1 := Nat.nth Nat.Prime n
    ((Ioo pn pn1).filter IsPrimePow).card

/--
It is conjectured that $a(n) \le 2$ for all $n$.-/
def conjecture : Prop :=
  ∀ (n : ℕ),
    a n ≤ 2

#well_defined_obligations conjecture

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

/--
Conjecture: the sequence contains 8 zeros.-/
def conjecture1 : Prop :=
  Set.ncard {n : ℕ | a n = 0} = 8

#well_defined_obligations conjecture1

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
def next (n : ℕ) : ℕ :=
  Nat.minFac (∏ d ∈ n.divisors, (d + n / d))

/-- Product of the first $n$ terms of Chua's sequence. -/
def product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)

/-- Chua's sequence, extended by $a(0) = 1$. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)

/-- Does Chua's sequence contain every prime? -/
def conjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p

#well_defined_obligations conjecture

end OeisA167604

end Problem12

/-! ## 13. Numbers $n$ such that $\phi(n) = \phi(n + \phi(n))$

Source: [FormalConjectures/OEIS/108569.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/108569.lean).
-/

section Problem13

namespace OeisA108569

open scoped Nat

/-- The predicate defining whether $k$ belongs to the sequence. -/
def A (k : ℕ) : Prop := 0 < k ∧ φ k = φ (k + φ k)

/--
The primary defining sequence `a`.
`a n` is the $(n+1)$-th positive integer $k$ such that $\phi(k) = \phi(k + \phi(k))$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  n.nth A

/-- Conjecture: Except for the first term all terms are even. -/
def conjecture : Prop :=
  ∀ n, 0 < n → Even (a n)

#well_defined_obligations conjecture

end OeisA108569

end Problem13

/-! ## 14. Home primes (OEIS A037274)

Source: [FormalConjectures/OEIS/37274.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/37274.lean).
-/

section Problem14

namespace OeisA37274

/-- The number of decimal digits of a natural number, counting zero as one digit. -/
def decimalDigitCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else (Nat.digits 10 n).length

/-- Append the decimal digits of `b` to those of `a`. -/
def decimalAppend (a b : ℕ) : ℕ :=
  a * 10 ^ decimalDigitCount b + b

/-- Concatenate the prime factors of `n` in nondecreasing order, retaining multiplicity. -/
def primeFactorSplice (n : ℕ) : ℕ :=
  n.primeFactorsList.foldl decimalAppend 0

/-- A starting value reaches a prime after finitely many prime-factor splicing steps. -/
def ReachesPrime (n : ℕ) : Prop :=
  ∃ k : ℕ, ((primeFactorSplice^[k]) n).Prime

/-- Every integer at least two reaches a home prime. -/
def home_prime_conjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ReachesPrime n

#well_defined_obligations home_prime_conjecture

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

/--
Conjecture: There are infinitely many primes in this sequence.
-/
def conjecture : Prop :=
  Set.Infinite {n : ℕ | (a n).Prime}

#well_defined_obligations conjecture

end OeisA109845

end Problem15
