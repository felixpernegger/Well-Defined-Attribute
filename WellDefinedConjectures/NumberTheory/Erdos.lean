import WellDefinedConjectures.MathlibTags

/-!
# Open conjectures in number theory: Erdős problems

17 open conjectures from Erdős problems, taken from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2424bb4`),
Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
For the changes made, see `WellDefinedConjectures.NumberTheory`. Each conjecture is in its own
section, followed by `#well_defined_obligations`.
-/

set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false

/-! ## 1. Erdős Problem 470

Source: [FormalConjectures/ErdosProblems/470.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/470.lean).
-/

section Problem1 --done

namespace Erdos470

/--
Primitive weird numbers are weird numbers such that no proper divisor of $n$ are weird.
-/
@[well_defined for body]
def PrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

well_defined_iff (n : ℕ) : PrimitiveWeird n if n ≠ 0 := by
  wd_unfold
  simp only [ne_eq, Nat.mem_properDivisors, and_imp, and_iff_left_iff_imp]
  intro n hn
  refine ⟨by grind, fun _ ↦ ?_⟩
  intro d hd dn
  contrapose! hn
  simp_all

/--
The abundancy index is the sum of the divisors of $n$ divided by $n$.
-/
@[well_defined for body]
def AbundancyIndex (n : ℕ) : ℚ := (∑ d ∈ n.divisors, d) / n

well_defined_iff (n : ℕ) : AbundancyIndex n if n ≠ 0 := by
  wd_unfold
  simp

/--
Are there any odd weird numbers?

## This was changed: n.Weird and Odd n switched
-/
@[well_defined for body]
def erdos_470.parts.i : Prop :=
  ∃ n : ℕ, Odd n ∧ n.Weird

well_defined_iff : erdos_470.parts.i if []

prove_well_defined erdos_470.parts.i

end Erdos470

end Problem1

/-! ## 2. Erdős Problem 1203

Source: [FormalConjectures/ErdosProblems/1203.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1203.lean).
-/

section Problem2 --done

open Filter Real

open scoped ArithmeticFunction.omega

namespace Erdos1203

declare_well_defined (x : ℝ) : Real.log x if 0 < x

/--
If $\omega(n)$ counts the number of distinct prime divisors of $n$ then let
$F(n)=\max_k \omega(n+k)\frac{\log\log k}{\log k}.$

## This was changed: 1 < k assumption added
-/
@[well_defined for body]
noncomputable def F (n : ℕ) : ℝ :=
  ⨆ k : ℕ, ⨆ _ : 1 < k, (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))

well_defined_iff (n : ℕ) : F n if [] := by
  wd_unfold
  simp only [ne_eq, Nat.add_eq_zero_iff, not_and, Nat.cast_pos, log_eq_zero, Nat.cast_eq_zero,
    Nat.cast_eq_one, not_or, iff_true]
  intro k
  refine ⟨by grind, by grind, ?_, by grind⟩
  intro k hk
  refine log_pos ?_
  simpa

/--
Prove that $F(n)\to \infty$ as $n\to \infty$.
-/
@[well_defined for body]
def erdos_1203 : Prop :=
  Tendsto F atTop atTop

#well_defined_obligations erdos_1203

prove_well_defined erdos_1203

end Erdos1203

end Problem2

/-! ## 3. Erdős Problem 1052

Source: [FormalConjectures/ErdosProblems/1052.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean).
-/

section Problem3 --done

namespace Erdos1052

@[well_defined for body if 1 ≤ b]
def a (b : Nat) : Nat := b - 1

#well_defined_obligations a

well_defined_iff (b : ℕ) : a b if [b ≠ 0, 1 ≤ b]

#well_defined_at a 0

theorem test : a 0 = 0 := by

  sorry

set_option well_defined.autoDischarge false in
prove_well_defined test by
  wd_unfold

  sorry

-- ## important
declare_well_defined {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
  s.filter p if ∀ x ∈ s, WellDefined.DefinedAt p x

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
@[well_defined for body]
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

#well_defined_obligations properUnitaryDivisors

well_defined_iff (n : ℕ) : properUnitaryDivisors n if []

example : properUnitaryDivisors 0 = ∅ := by
  unfold properUnitaryDivisors
  simp

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
@[well_defined for body]
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

/--
Are there only finitely many unitary perfect numbers? -/
@[well_defined for body]
def erdos_1052 : Prop :=
  {n | IsUnitaryPerfect n}.Finite

#well_defined_obligations erdos_1052

prove_well_defined erdos_1052

end Erdos1052

end Problem3

/-! ## 4. Erdős Problem 950

Source: [FormalConjectures/ErdosProblems/950.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/950.lean).
-/

section Problem4

open Filter

open scoped Asymptotics Nat.Prime

namespace Erdos950

/--
Let $f(n) = \sum_{p<n}\frac{1}{n-p}$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Prime, (1 : ℝ) / (n - p : ℝ)

/--
Is it true that $\liminf f(n)=1$?
-/
def erdos_950.parts.i : Prop :=
  atTop.liminf (fun n : ℕ ↦ (f n : EReal)) = 1

#well_defined_obligations erdos_950.parts.i

end Erdos950

end Problem4

/-! ## 5. Erdős Problem 261

Source: [FormalConjectures/ErdosProblems/261.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/261.lean).
-/

section Problem5

open scoped Cardinal

namespace Erdos261

/-- A natural number $n$ is said to have property `Erdos261Prop` if there exist $t \ge 2$
pairwise distinct positive integers $a_1, \ldots, a_t$ such that
$n / 2^n = \sum_{1 \le k \le t} a_k / 2^{a_k}$. -/
@[well_defined for body]
def Erdos261Prop (n : ℕ) : Prop := ∃ᵉ (t ≥ 2) (a : Fin t → ℕ), a.Injective ∧
  (1 ≤ a) ∧ n / (2 ^ n : ℚ) = ∑ k, (a k) / (2 ^ (a k) : ℚ)

well_defined_iff (n : ℕ) : Erdos261Prop n if [] := by
  wd_unfold
  simp

/-- A canonical infinite representation of a rational number $x$ by positive integers. The
denominators are strictly increasing so that reorderings are not counted as different
representations. -/
@[well_defined for body]
def Erdos261InfiniteRepresentation (x : ℚ) (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (1 ≤ a) ∧ Summable (fun k => (a k) / (2 ^ (a k) : ℚ)) ∧
    x = ∑' k, (a k) / (2 ^ (a k) : ℚ)

well_defined_iff (x : ℚ) (a : ℕ → ℕ) : Erdos261InfiniteRepresentation x a if [] := by
  wd_unfold
  simp

/-- Do all positive integers $n$ have the required property? -/
def erdos_261.parts.ii : Prop :=
  ∀ n > 0, Erdos261Prop n

#well_defined_obligations erdos_261.parts.ii

end Erdos261

end Problem5

/-! ## 6. Erdős Problem 264

Source: [FormalConjectures/ErdosProblems/264.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/264.lean).
-/

section Problem6

namespace Erdos264

open Filter

open scoped ENNReal Asymptotics

/--
A sequence $a_n$ of integers is called an irrationality sequence if for every bounded sequence of integers $b_n$ with $a_n + b_n \neq 0$ and
$b_n \neq 0$ for all $n$, the sum
$$
  \sum \frac{1}{a_n + b_n}
$$
is irrational.

Note: there are other possible definitions of this concept. See
FormalConjectures/ErdosProblems/263.lean for another possible definition.
## This Was changed
-/
@[well_defined for body]
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  (Summable fun n ↦ (1 : ℝ) / ((a n : ℤ) + b n)) ∧
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

well_defined_iff (a : ℕ → ℕ) : IsIrrationalitySequence a if [] := by
  wd_unfold
  simp only [Set.mem_range, not_exists, Int.cast_natCast, ne_eq, one_div, iff_true]
  intro a
  refine ⟨?_, ?_⟩
  · intros
    rename_i h' _ n
    specialize h' n
    contrapose h'
    apply Int.cast_inj (α := ℝ).mp
    simp [← h']
  · simp only [imp_self, implies_true, and_true]
    intros
    rename_i h' _ _ n
    specialize h' n
    contrapose h'
    apply Int.cast_inj (α := ℝ).mp
    simp [← h']

@[well_defined if n ≠ 0] def dep (n : ℕ) : Fin (10 / n + 1) := 0

#well_defined_obligations IsIrrationalitySequence

/--
Is $n!$ an example of an irrationality sequence?
-/
@[well_defined for body]
def erdos_264.parts.ii : Prop :=
  IsIrrationalitySequence Nat.factorial

prove_well_defined erdos_264.parts.ii

end Erdos264

end Problem6

/-! ## 7. Erdős Problem 413

Source: [FormalConjectures/ErdosProblems/413.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/413.lean).
-/

section Problem7

open ArithmeticFunction

open scoped omega Omega

namespace Erdos413

/-- `IsBarrier f n` means `n` is a barrier for the real-valued function `f`,
i.e. `(m : ℝ) + f m ≤ (n : ℝ)` for all `m < n`. -/
@[well_defined]
def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, (m : ℝ) + f m ≤ n

/-- Are there infinitely many barriers for `ω`? -/
def erdos_413.parts.i : Prop :=
  { n | IsBarrier (fun m => ω m) n }.Infinite

#well_defined_obligations erdos_413.parts.i

/-- `expProd n` is `∏ kᵢ` when `n = ∏ pᵢ ^ kᵢ`, i.e. the product of the prime exponents of `n`. -/
def expProd (n : ℕ) : ℕ :=
  n.factorization.prod fun _ e => e

end Erdos413

end Problem7

/-! ## 8. Erdős Problem 17

Source: [FormalConjectures/ErdosProblems/17.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/17.lean).
-/

section Problem8

open Filter Asymptotics Real

namespace Erdos17

/-- A prime $p$ is a cluster prime if every even natural number
$n \le p - 3$ can be written as a difference of two primes
$q_1 - q_2$ with $q_1, q_2 \le p$. -/
@[prove_well_defined]
def IsClusterPrime (p : ℕ) : Prop :=
  p.Prime ∧
    ∀ {n : ℕ}, Even n → n ≤ (p - 3 : ℤ) →
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
        q₁ ≤ p ∧ q₂ ≤ p ∧ n = (q₁ - q₂ : ℤ)

/-- **Erdős Problem 17.** Are there infinitely many cluster primes? -/
def erdos_17 : Prop :=
  {p : ℕ | IsClusterPrime p}.Infinite

prove_well_defined erdos_17

/-- The counting function of cluster primes $\le n$. -/
noncomputable def clusterPrimeCount (n : ℕ) : ℕ :=
  Nat.card {p : ℕ | p ≤ n ∧ IsClusterPrime p}

end Erdos17

end Problem8

/-! ## 9. Erdős Problem 1099

Source: [FormalConjectures/ErdosProblems/1099.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1099.lean).
-/

section Problem9

open Filter

namespace Erdos1099

/--
For $\alpha>1$ and the divisors $1=d_1<\cdots<d_{\tau(n)}=n$ of $n$,
$$h_\alpha(n) = \sum_i \left( \frac{d_{i+1}}{d_i}-1\right)^\alpha.$$
-/
noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

/-- Is $h_\alpha(n!)$ bounded? -/
def erdos_1099.variants.factorial : Prop :=
  ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α n.factorial ≤ C

#well_defined_obligations erdos_1099.variants.factorial

end Erdos1099

end Problem9

/-! ## 10. Erdős Problem 68

Source: [FormalConjectures/ErdosProblems/68.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/68.lean).
-/

section Problem10

namespace Erdos68

/--
Is
$$\sum_{n=2}^\infty \frac{1}{n!-1}$$
irrational?
-/
def erdos_68 : Prop :=
  Irrational (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ))

#well_defined_obligations erdos_68

end Erdos68

end Problem10

/-! ## 11. Erdős Problem 1072

Source: [FormalConjectures/ErdosProblems/1072.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1072.lean).
-/

section Problem11

open Nat Filter Finset Set

open scoped Topology

namespace Erdos1072

/-- For any prime $p$, let $f(p)$ be the least integer such that $f(p)! + 1 \equiv 0 \mod p$. -/
noncomputable def f (p : ℕ) : ℕ := sInf {n | (n)! + 1 ≡ 0 [MOD p]}

/-- Is it true that there are infinitely many $p$ for which $f(p) = p − 1$? -/
def erdos_1072.parts.i : Prop :=
  Set.Infinite {p | p.Prime ∧ f p = p - 1}

--set_option well_defined.autoDischarge false in
prove_well_defined erdos_1072.parts.i by
  exact Prime.one_le h

#well_defined_obligations erdos_1072.parts.i

end Erdos1072

end Problem11

/-! ## 12. Erdős Problem 373

Source: [FormalConjectures/ErdosProblems/373.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/373.lean).
-/

section Problem12

open scoped Nat

namespace Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n-1 > a₁`.
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/--
Show that the equation `n!=a_1!a_2!···a_k!`, with `n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k`, has
only finitely many solutions.
-/
def erdos_373 : Prop :=
  S.Finite

#well_defined_obligations erdos_373

end Erdos373

end Problem12

/-! ## 13. Erdős Problem 376

Source: [FormalConjectures/ErdosProblems/376.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/376.lean).
-/

section Problem13

namespace Erdos376

/--
Are there infinitely many $n$ such that ${2n\choose n}$ is coprime to $105$?
-/
def erdos_376 : Prop :=
  { (n : ℕ) | n.centralBinom.Coprime 105 }.Infinite

#well_defined_obligations erdos_376

end Erdos376

end Problem13

/-! ## 14. Erdős Problem 249

Source: [FormalConjectures/ErdosProblems/249.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/249.lean).
-/

section Problem14

open scoped Nat

namespace Erdos249

/--
Is
$$\sum_{n} \frac{\phi(n)}{2^n}$$
irrational? Here $\phi$ is the Euler totient function.
-/
@[well_defined for body]
def erdos_249 : Prop :=
  Irrational (∑' n : ℕ, (φ n) / (2 ^ n))

prove_well_defined erdos_249 by sorry

end Erdos249

end Problem14

/-! ## 15. Erdős Problem 454

Source: [FormalConjectures/ErdosProblems/454.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/454.lean).
-/

section Problem15

open Filter

namespace Erdos454

/-- Define `f n` to be the minimum of `(n + i).nth Prime + (n - i).nth Prime` over `0 < i < n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ⨅ i : {i : Fin n // 0 < (i : ℕ)}, (n + i).nth Prime + (n - i).nth Prime

/-- Is it true that `limsup (fun n => (f n - 2 * n.nth Prime : ℕ∞)) atTop = ⊤`? -/
def erdos_454 : Prop :=
  limsup (fun n => (f n - 2 * n.nth Prime : ℕ∞)) atTop = ⊤

#well_defined_obligations erdos_454

end Erdos454

end Problem15

/-! ## 16. Erdős Problem 826

Source: [FormalConjectures/ErdosProblems/826.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/826.lean).
-/

section Problem16

open scoped ArithmeticFunction.sigma

namespace Erdos826

/--
Are there infinitely many $n$ such that, for all $k\geq 1$
$$
  \tau(n + k) \ll k?
$$
-/
def erdos_826 : Prop :=
  ∃ C > (0 : ℝ), { n | ∀ k ≥ 1, σ 0 (n + k) ≤ C * k }.Infinite

#well_defined_obligations erdos_826

end Erdos826

end Problem16

/-! ## 17. Erdős Problem 727

Source: [FormalConjectures/ErdosProblems/727.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/727.lean).
-/

section Problem17

open scoped Nat

namespace Erdos727

/--
Let $k ≥ 2$. Does $((n+k)!)^2∣(2n)!$ hold for infinitely many $n$?
-/
def erdos_727 : Prop :=
  ∀ k ≥ 2,
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

#well_defined_obligations erdos_727

end Erdos727

end Problem17
