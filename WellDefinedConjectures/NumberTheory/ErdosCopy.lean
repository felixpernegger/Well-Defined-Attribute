import WellDefinedConjectures.MathlibTags

/-!
# Open conjectures in number theory: Erdős problems

17 open conjectures from Erdős problems, taken from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2424bb4`),
Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
For the changes made, see `WellDefinedConjectures.NumberTheory`. Each conjecture is in its own
section, followed by `#well_defined_obligations`.

This is a copy of `WellDefinedConjectures.NumberTheory.Erdos` in which all problems are tagged and
proven well defined. Definitions that had to be changed are marked with `## This was changed`.
-/

set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false

/-! ## Additional tags for Mathlib definitions -/

section MathlibTags

open WellDefined

-- `{x ∈ s | p x}` only evaluates `p` on the elements of `s`.
declare_well_defined {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
  s.filter p if ∀ x ∈ s, DefinedAt (p x)

-- Big operators only evaluate the function on the elements of the finset.
declare_well_defined {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M) :
  Finset.sum s f if ∀ x ∈ s, DefinedAt (f x)

declare_well_defined {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
  Finset.prod s f if ∀ x ∈ s, DefinedAt (f x)

-- Indexed suprema and infima, as `sSup` and `sInf` in `MathlibTags`.
declare_well_defined {α : Type*} {ι : Sort*} [ConditionallyCompleteLinearOrderBot α] (f : ι → α) :
  iSup f if [Nonempty ι, BddAbove (Set.range f)]

declare_well_defined {α : Type*} {ι : Sort*} [ConditionallyCompleteLinearOrderBot α] (f : ι → α) :
  iInf f if [Nonempty ι, BddBelow (Set.range f)]

declare_well_defined {ι : Sort*} (f : ι → ℝ) : iSup f if [Nonempty ι, BddAbove (Set.range f)]

declare_well_defined {ι : Sort*} (f : ι → ℝ) : iInf f if [Nonempty ι, BddBelow (Set.range f)]

-- `limsup` and `liminf` are junk for unbounded functions (always fine in complete lattices, see
-- the discharger below).
declare_well_defined {α β : Type*} [ConditionallyCompleteLattice α] (u : β → α) (f : Filter β) :
  Filter.limsup u f if [f.IsBoundedUnder (· ≤ ·) u, f.IsCoboundedUnder (· ≤ ·) u]

declare_well_defined {α β : Type*} [ConditionallyCompleteLattice α] (u : β → α) (f : Filter β) :
  Filter.liminf u f if [f.IsBoundedUnder (· ≥ ·) u, f.IsCoboundedUnder (· ≥ ·) u]

-- The docstring says `Nat.card α = 0` for infinite `α`, but this is a junk value.
declare_well_defined (α : Type*) : Nat.card α if Finite α

-- The docstring says that `[].headI = default`, but this is a junk value.
declare_well_defined {α : Type*} [Inhabited α] (l : List α) : l.headI if l ≠ []

-- `0 ^ y = 0` for `y < 0`, and for negative bases the docstring calls the definition "somewhat
-- arbitrary".
declare_well_defined (x y : ℝ) : x ^ y if [0 ≤ x, x = 0 → 0 ≤ y]

-- `Nat.factorization 0 = 0` is not documented.
declare_well_defined (n : ℕ) : n.factorization if n ≠ 0

-- Arithmetic functions are `0` at `0` (as `ω` in `MathlibTags`).
declare_well_defined (k n : ℕ) : ArithmeticFunction.sigma k n if n ≠ 0

-- Truncated subtraction, also `⊤ - ⊤ = 0`.
declare_well_defined (a b : ℕ∞) : a - b if [b ≤ a, b ≠ ⊤]

/-! The following tags were added for the copies of `Green`, `OEIS` and `Wikipedia`. -/

/-- `Nat.iterate` without well-definedness conditions, to state the conditions of `Nat.iterate`
(with `f^[i] x` there, checking the conditions would recurse forever, although `f^[i] x` is only
needed when `f` is defined at `x, …, f^[i - 1] x`, which the conditions assume for smaller `i`). -/
abbrev rawIterate {α : Type*} (f : α → α) (k : ℕ) (x : α) : α := f^[k] x

-- `rawIterate` is not checked (otherwise its argument `f` would have to be well defined
-- everywhere): the vacuous `DefinedAt` condition exempts `f`.
declare_well_defined {α : Type*} (f : α → α) (k : ℕ) (x : α) :
  rawIterate f k x if ∀ y ∈ (∅ : Set α), DefinedAt (f y)

-- `f^[k] x` only evaluates `f` at `x, f x, …, f^[k - 1] x`.
declare_well_defined {α : Type*} (f : α → α) (k : ℕ) (x : α) :
  f^[k] x if ∀ i < k, DefinedAt (f (rawIterate f i x))

-- The image only evaluates the function on the elements of the finset.
declare_well_defined {α β : Type*} [DecidableEq β] (f : α → β) (s : Finset α) :
  s.image f if ∀ x ∈ s, DefinedAt (f x)

-- The docstring says `s.ncard = 0` for infinite `s`, but this is a junk value.
declare_well_defined {α : Type*} (s : Set α) : s.ncard if s.Finite

-- As `ω` in `MathlibTags`.
declare_well_defined (n : ℕ) : ArithmeticFunction.cardFactors n if n ≠ 0

-- `Nat.primeFactorsList 0 = []` is not documented.
declare_well_defined (n : ℕ) : n.primeFactorsList if n ≠ 0

end MathlibTags

-- Boundedness side conditions of `limsup` and `liminf` in complete lattices.
macro_rules | `(tactic| wd_discharger) => `(tactic| isBoundedDefault)

/-- There are infinitely many primes (used for the conditions of `Nat.nth Nat.Prime`). -/
theorem encard_setOf_nat_prime : {p : ℕ | p.Prime}.encard = ⊤ :=
  Set.encard_eq_top_iff.mpr Nat.infinite_setOfPred_prime

theorem encard_setOf_prime : {p : ℕ | Prime p}.encard = ⊤ :=
  Set.encard_eq_top_iff.mpr (by simpa only [Nat.prime_iff] using Nat.infinite_setOfPred_prime)

-- `n < encard {p | p.Prime}`, the condition of `Nat.nth Nat.Prime n`.
macro_rules
  | `(tactic| wd_discharger) =>
    `(tactic| (intros; simp only [encard_setOf_nat_prime, encard_setOf_prime,
      ENat.natCast_lt_top]; done))

/-! ## 1. Erdős Problem 470

Source: [FormalConjectures/ErdosProblems/470.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/470.lean).
-/

section Problem1 --done

namespace Erdos470

/--
Primitive weird numbers are weird numbers such that no proper divisor of $n$ are weird.
-/
@[well_defined n if n ≠ 0 by exact (Nat.pos_of_mem_properDivisors ‹_›).ne']
def PrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

/--
The abundancy index is the sum of the divisors of $n$ divided by $n$.
-/
@[well_defined n if n ≠ 0]
def AbundancyIndex (n : ℕ) : ℚ := (∑ d ∈ n.divisors, d) / n

/--
Are there any odd weird numbers?

## This was changed: n.Weird and Odd n switched
-/
@[well_defined]
def erdos_470.parts.i : Prop :=
  ∃ n : ℕ, Odd n ∧ n.Weird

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

## This was changed: 1 < k assumption added. Then (with `iSup` tagged) changed again: the
supremum is taken over the subtype `{k : ℕ // 1 < k}` instead of `⨆ k : ℕ, ⨆ _ : 1 < k, …`.
Before, for `k ≤ 1` the inner supremum over the empty type `1 < k` was used, which is the junk
value `0` in `ℝ`. (This does not change `F`, since the value at `k = 3` is positive.)
-/
-- Skipped (evidently true, but not trivial): positivity of `log k` for `k > 1` and boundedness of the supremum.
@[well_defined by all_goals sorry]
noncomputable def F (n : ℕ) : ℝ :=
  ⨆ k : {k : ℕ // 1 < k}, (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))

#well_defined_obligations F

/--
Prove that $F(n)\to \infty$ as $n\to \infty$.
-/
@[well_defined]
def erdos_1203 : Prop :=
  Tendsto F atTop atTop

#well_defined_obligations erdos_1203

end Erdos1203

end Problem2

/-! ## 3. Erdős Problem 1052

Source: [FormalConjectures/ErdosProblems/1052.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean).
-/

section Problem3 --done

namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
@[well_defined]
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

example : properUnitaryDivisors 0 = ∅ := by
  unfold properUnitaryDivisors
  simp

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
@[well_defined]
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

/--
Are there only finitely many unitary perfect numbers? -/
@[well_defined]
def erdos_1052 : Prop :=
  {n | IsUnitaryPerfect n}.Finite

#well_defined_obligations erdos_1052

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
@[well_defined by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx
  exact sub_ne_zero.mpr (by exact_mod_cast hx.1.ne')]
noncomputable def f (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Prime, (1 : ℝ) / (n - p : ℝ)

#well_defined_obligations f

/--
Is it true that $\liminf f(n)=1$?
-/
@[well_defined]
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
@[well_defined]
def Erdos261Prop (n : ℕ) : Prop := ∃ᵉ (t ≥ 2) (a : Fin t → ℕ), a.Injective ∧
  (1 ≤ a) ∧ n / (2 ^ n : ℚ) = ∑ k, (a k) / (2 ^ (a k) : ℚ)

/-- A canonical infinite representation of a rational number $x$ by positive integers. The
denominators are strictly increasing so that reorderings are not counted as different
representations. -/
@[well_defined]
def Erdos261InfiniteRepresentation (x : ℚ) (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (1 ≤ a) ∧ Summable (fun k => (a k) / (2 ^ (a k) : ℚ)) ∧
    x = ∑' k, (a k) / (2 ^ (a k) : ℚ)

/-- Do all positive integers $n$ have the required property? -/
@[well_defined]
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
-- Skipped (evidently true, but not trivial): `0 ∉ Set.range (a + b)` up to casts.
@[well_defined by all_goals sorry]
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  (Summable fun n ↦ (1 : ℝ) / ((a n : ℤ) + b n)) ∧
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

#well_defined_obligations IsIrrationalitySequence

/--
Is $n!$ an example of an irrationality sequence?
-/
@[well_defined]
def erdos_264.parts.ii : Prop :=
  IsIrrationalitySequence Nat.factorial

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
i.e. `(m : ℝ) + f m ≤ (n : ℝ)` for all `0 < m < n`.

## This was changed: only `0 < m` is considered (as in Erdős' formulation, where `f` is a function
on the positive integers), so that `f` only has to be well defined at `0 < m < n`. Before,
`erdos_413.parts.i` evaluated `ω 0`. (This does not change the statement, since `ω 0 = 0`.)
-/
@[well_defined if ∀ m, 0 < m → m < n → WellDefined.DefinedAt (f m)]
def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, 0 < m → (m : ℝ) + f m ≤ n

/-- Are there infinitely many barriers for `ω`? -/
@[well_defined]
def erdos_413.parts.i : Prop :=
  { n | IsBarrier (fun m => ω m) n }.Infinite

#well_defined_obligations erdos_413.parts.i

/-- `expProd n` is `∏ kᵢ` when `n = ∏ pᵢ ^ kᵢ`, i.e. the product of the prime exponents of `n`. -/
@[well_defined n if n ≠ 0]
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
@[well_defined]
def IsClusterPrime (p : ℕ) : Prop :=
  p.Prime ∧
    ∀ {n : ℕ}, Even n → n ≤ (p - 3 : ℤ) →
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
        q₁ ≤ p ∧ q₂ ≤ p ∧ n = (q₁ - q₂ : ℤ)

/-- **Erdős Problem 17.** Are there infinitely many cluster primes? -/
@[well_defined]
def erdos_17 : Prop :=
  {p : ℕ | IsClusterPrime p}.Infinite

/-- The counting function of cluster primes $\le n$. -/
@[well_defined by exact ((Set.finite_le_nat n).subset fun _ hp => hp.1).to_subtype]
noncomputable def clusterPrimeCount (n : ℕ) : ℕ :=
  Nat.card {p : ℕ | p ≤ n ∧ IsClusterPrime p}

#well_defined_obligations clusterPrimeCount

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
-- Skipped (evidently true, but not trivial): facts about the divisors of `n ≠ 0`.
@[well_defined α n if n ≠ 0 by all_goals sorry]
noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

theorem encard_dvd {n : ℕ} (hn : n ≠ 0) : {d | d ∣ n}.encard = n.divisors.card := by
  have : {d | d ∣ n} = (n.divisors : Set ℕ) := by ext d; simp [hn]
  rw [this, Set.encard_coe_eq_coe_finsetCard]

/-- Is $h_\alpha(n!)$ bounded? -/
@[well_defined]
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
-- Skipped (evidently true, but not trivial): `(n + 2)! - 1 ≠ 0` and summability of `1 / ((n + 2)! - 1)`.
@[well_defined by all_goals sorry]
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
@[well_defined if p.Prime by
  have := Fact.mk h_wd
  refine ⟨p - 1, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.wilsons_lemma]
  ring]
noncomputable def f (p : ℕ) : ℕ := sInf {n | (n)! + 1 ≡ 0 [MOD p]}

#well_defined_obligations f

-- By Wilson's theorem, `(p - 1)! + 1 ≡ 0 [MOD p]`.

/-- Is it true that there are infinitely many $p$ for which $f(p) = p − 1$? -/
@[well_defined by exact ‹Nat.Prime _›.one_lt.le]
def erdos_1072.parts.i : Prop :=
  Set.Infinite {p | p.Prime ∧ f p = p - 1}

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

## This was changed: `l ≠ []` was added, and `l.headI < (n - 1 : ℕ)` was replaced by
`l.headI + 1 < n`. Before, `[].headI` and `0 - 1` were used (for `l = []`, `n ≤ 1`), but this does
not change the set.
-/
@[well_defined]
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l ≠ [] ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI + 1 < n ∧ ∀ a ∈ l, 1 < a }

#well_defined_obligations S

/--
Show that the equation `n!=a_1!a_2!···a_k!`, with `n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k`, has
only finitely many solutions.
-/
@[well_defined]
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
@[well_defined]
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
-- Skipped (evidently true, but not trivial): summability of `φ n / 2 ^ n`.
@[well_defined by all_goals sorry]
def erdos_249 : Prop :=
  Irrational (∑' n : ℕ, (φ n) / (2 ^ n))

#well_defined_obligations erdos_249

end Erdos249

end Problem14

/-! ## 15. Erdős Problem 454

Source: [FormalConjectures/ErdosProblems/454.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/454.lean).
-/

section Problem15

open Filter

namespace Erdos454

/-- Define `f n` to be the minimum of `(n + i).nth Prime + (n - i).nth Prime` over `0 < i < n`. -/
-- Skipped (evidently true, but not trivial): nonemptiness of the index type.
@[well_defined by all_goals first | exact OrderBot.bddBelow _ | sorry]
noncomputable def f (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ⨅ i : {i : Fin n // 0 < (i : ℕ)}, (n + i).nth Prime + (n - i).nth Prime

#well_defined_obligations f

theorem encard_prime : {p : ℕ | Prime p}.encard = ⊤ :=
  Set.encard_eq_top_iff.mpr (by simpa only [Nat.prime_iff] using Nat.infinite_setOfPred_prime)

/-- Is it true that `limsup (fun n => (f n - 2 * n.nth Prime : ℕ∞)) atTop = ⊤`?

## This was changed: the difference is taken in `ℝ` (and then cast to `EReal`) instead of `ℕ∞`.
Before, the truncated subtraction of `ℕ∞` was used whenever `f n < 2 * n.nth Prime`. (This does
not change the statement: the `limsup` of the truncated sequence is `⊤` iff the `limsup` of the
sequence is.)
-/
@[well_defined]
def erdos_454 : Prop :=
  limsup (fun n => ((f n - 2 * n.nth Prime : ℝ) : EReal)) atTop = ⊤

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
@[well_defined]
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
@[well_defined]
def erdos_727 : Prop :=
  ∀ k ≥ 2,
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

#well_defined_obligations erdos_727

end Erdos727

end Problem17
