import WellDefinedConjectures.NumberTheory.ErdosCopy

/-!
# Open conjectures in number theory: Ben Green's open problems

3 open conjectures from Ben Green's open problems, taken from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `2424bb4`),
Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
For the changes made, see `WellDefinedConjectures.NumberTheory`. Each conjecture is in its own
section, followed by `#well_defined_obligations`.

This is a copy of `WellDefinedConjectures.NumberTheory.Green` in which all problems are tagged and
proven well defined (the tags for Mathlib definitions are in
`WellDefinedConjectures.NumberTheory.ErdosCopy`). Definitions that had to be changed are marked
with `## This was changed`.
-/

set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false

/-! ## 1. Green's Open Problem 64

Source: [FormalConjectures/GreensOpenProblems/64.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/64.lean).
-/

section Problem1

open ArithmeticFunction

open scoped ArithmeticFunction.Omega

namespace Green64

/--
Do there exist infinitely many primes $p$ for which $p - 2$ has an odd number of prime factors,
counted with multiplicity (i.e. $\Omega(p - 2)$ is odd)?

## This was changed: `p ≠ 2` was added. Before, `Ω 0` was used for `p = 2` (this does not change
the set, since `Ω 0 = 0` is even).
-/
@[well_defined for body]
def green_64 : Prop :=
  {p : ℕ | p.Prime ∧ p ≠ 2 ∧ Odd (Ω (p - 2))}.Infinite

#well_defined_obligations green_64

well_defined_iff : green_64 if [] := by
  wd_unfold
  simp only [iff_true]
  refine ⟨fun p hp _ => hp.two_le, fun p hp h2 => ?_⟩
  have := hp.two_le
  omega

prove_well_defined green_64

end Green64

end Problem1

/-! ## 2. Ben Green's Open Problem 66

Source: [FormalConjectures/GreensOpenProblems/66.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/66.lean).
-/

section Problem2

open Filter

namespace Green66

/-- A natural number is a sum of two squares if it can be written as `a ^ 2 + b ^ 2`. -/
@[well_defined]
def IsSumOfTwoSquares (n : ℕ) : Prop :=
  ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/--
Is there always a sum of two squares between $X - \frac{1}{10}X^{1/4}$ and $X$?
We formalize this as an eventual statement for sufficiently large real $X$.

## This was changed: `0 ≤ X →` was added. Before, `X ^ (1 / 4 : ℝ)` was used for negative `X`
(this does not change the statement, since it is only about large `X`).
-/
@[well_defined for body]
def green_66 : Prop :=
  ∀ᶠ X : ℝ in atTop, 0 ≤ X →
        ∃ n : ℕ, IsSumOfTwoSquares n ∧
          (n : ℝ) ∈ Set.Icc (X - (1 / 10 : ℝ) * X ^ (1 / 4 : ℝ)) X

#well_defined_obligations green_66

well_defined_iff : green_66 if []

prove_well_defined green_66

end Green66

end Problem2

/-! ## 3. Ben Green's Open Problem 60

Source: [FormalConjectures/GreensOpenProblems/60.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/60.lean).
-/

section Problem3

open scoped Pointwise

namespace Green60

/--
Is there an absolute constant $c > 0$ such that, whenever $A ⊆ \mathbb{N}$ is a set of squares
with $|A| ≥ 2$, the sumset $A + A$ satisfies $|A + A| ≥ |A|^{1 + c}$?
-/
@[well_defined for body]
def green_60 : Prop :=
  ∃ c > (0 : ℝ),
      ∀ (A : Finset ℕ),
        (∀ a ∈ A, IsSquare a) →
        2 ≤ A.card →
          ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c)

#well_defined_obligations green_60

well_defined_iff : green_60 if []

prove_well_defined green_60

end Green60

end Problem3
