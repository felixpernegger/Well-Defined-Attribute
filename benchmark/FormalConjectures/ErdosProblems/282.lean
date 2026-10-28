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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/282.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 282

*Reference:* [erdosproblems.com/282](https://www.erdosproblems.com/282)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/282.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Real

namespace Erdos282

/-- Let $A\subseteq \mathbb{N}$ be an infinite set and consider the following
greedy algorithm for a rational $x$: choose the minimal $n\in A$ not used so far such
that $n\geq 1/x$ and repeat with $x$ replaced by $x-\frac{1}{n}$.

This process of subtracting unit fractions is modelled in `greedyUnitFractionRem`.
At each step `t : ℕ`, the function `greedyUnitFractionRem A x t` returns the remainder
of `x` with respect to the first `t + 1` unit fractions, with distinct denominators taken
from `A`. Once the remainder reaches `0` it stays `0`, and the process terminates. This
corresponds to producing a representation of `x` as the sum of distinct unit fractions with
denominators from `A`, however this function does not return this representation. -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then 0 else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

#well_defined_obligations greedyUnitFractionRem
attribute [well_defined if A.Infinite by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals
    have hx : 0 < 1 / x := one_div_pos.2 (lt_of_not_ge ‹¬x ≤ 0›)
    have hne : {n | n ∈ A ∧ 1 / x ≤ (n : ℚ)}.Nonempty := by
      obtain ⟨n, hn, hlt⟩ := h_wd.exists_gt ⌈1 / x⌉₊
      exact ⟨n, hn, (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)⟩
    first
      | exact hne
      | exact (lt_of_lt_of_le hx (Nat.sInf_mem hne).2).ne'
      | exact h_wd.diff (Set.finite_singleton _)
  ] greedyUnitFractionRem

@[category test, AMS 5]
theorem greedyUnitFractionRem_zero (n : ℕ) : greedyUnitFractionRem .univ (1 / n) 0 = 0 := by
  simp [greedyUnitFractionRem, Set.Ici_def]

@[category test, AMS 5]
theorem greedyUnitFractionRem_one (n : ℕ) : greedyUnitFractionRem .univ (1 / n) 1 = 0 := by
  simp [greedyUnitFractionRem, Set.Ici_def]

/-- Let $A\subseteq \mathbb{N}$ be an infinite set and consider the following
greedy algorithm for a rational $x\in (0,1)$: choose the minimal $n\in A$ not used
so far such that $n\geq 1/x$ and repeat with $x$ replaced by $x-\frac{1}{n}$. If this
terminates after finitely many steps then this produces a representation of
$x$ as the sum of distinct unit fractions with denominators from $A$.

Does this process always terminate if $x$ has odd denominator and $A$ is the
set of odd numbers? -/
@[category research open, AMS 5]
theorem erdos_282 {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den) :
    greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0 := by
  sorry

#well_defined_obligations erdos_282
attribute [well_defined by all_goals try wd_eventually] erdos_282

/-- More generally, for which pairs $x$ and $A$ does this process terminate? -/
@[category research open, AMS 5]
theorem erdos_282.variants.general (x : ℚ) (A : Set ℕ) :
      greedyUnitFractionRem A x =ᶠ[atTop] 0 ↔ (x, A) ∈ (answer(sorry) : Set (ℚ × Set ℕ)) := by
  sorry

#well_defined_obligations erdos_282.variants.general
attribute [well_defined by all_goals try wd_eventually] erdos_282.variants.general

/-- In 1202 Fibonacci observed that this process terminates for any $x$ when $A=\mathbb{N}$. -/
@[category textbook, AMS 5]
theorem erdos_282.variants.fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  sorry

#well_defined_obligations erdos_282.variants.fibonacci
attribute [well_defined by all_goals try wd_eventually] erdos_282.variants.fibonacci

/--
Graham has shown that $\frac{m}{n}$ is the sum of distinct unit fractions
with denominators $\equiv a\pmod{d}$ if and only if
$$\left(\frac{n}{(n,a,d)},\frac{d}{(a,d)}\right)=1.$$
Does the greedy algorithm always
terminate in such cases?
-/
@[category research open, AMS 5]
theorem erdos_282.variants.graham :
    answer(sorry) ↔ ∀ x : ℚ, x ∈ Set.Ioo 0 1 → ∀ a d : ℕ, 1 < d →
      (x.den / x.den.gcd (a.gcd d)).gcd (d / a.gcd d) = 1 →
      greedyUnitFractionRem { n | n ≡ a [MOD d] } x =ᶠ[atTop] 0 := by
  sorry

#well_defined_obligations erdos_282.variants.graham
attribute [well_defined by all_goals try wd_eventually] erdos_282.variants.graham

@[category test, AMS 5]
theorem greedyUnitFractionRem_sq_one : greedyUnitFractionRem { n | IsSquare n } 1 0 = 0 := by
  have : sInf {n : ℕ | IsSquare n ∧ 1 ≤ n} = 1 := IsLeast.csInf_eq <| by decide
  aesop (add simp [greedyUnitFractionRem])

/--
Graham has also shown that $x$ is the sum of distinct unit fractions with
square denominators if and only if $x\in [0,\pi^2/6-1)\cup [1,\pi^2/6)$. Does the
greedy algorithm for this always terminate? Erdős and Graham believe not - indeed, perhaps it
fails to terminate almost always.
-/
@[category research open, AMS 5]
theorem erdos_282.variants.sq :
    answer(sorry) ↔ ∀ x : ℚ, (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6) →
      greedyUnitFractionRem { n | IsSquare n } x =ᶠ[atTop] 0 := by
  sorry

#well_defined_obligations erdos_282.variants.sq
attribute [well_defined by all_goals try wd_eventually] erdos_282.variants.sq

end Erdos282
