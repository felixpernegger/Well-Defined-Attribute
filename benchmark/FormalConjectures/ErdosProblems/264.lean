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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/264.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 264

*Reference:* [erdosproblems.com/264](https://www.erdosproblems.com/264)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/264.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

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
-/
@[well_defined if [∀ (b : ℕ → ℤ), BddAbove (Set.range b) → BddBelow (Set.range b) → ((0 : ℤ) ∉ Set.range fun (n : ℕ) ↦ (↑(a n) : ℤ) + b n) → (0 : ℤ) ∉ Set.range b → ∀ (n : ℕ), HAdd.hAdd (α := ℝ) (↑(↑(a n) : ℤ) : ℝ) (↑(b n) : ℝ) ≠ (0 : ℝ),
    ∀ (b : ℕ → ℤ), BddAbove (Set.range b) → BddBelow (Set.range b) → ((0 : ℤ) ∉ Set.range fun (n : ℕ) ↦ (↑(a n) : ℤ) + b n) → (0 : ℤ) ∉ Set.range b → Summable (α := ℝ) fun (n : ℕ) ↦ (1 : ℝ) / HAdd.hAdd (α := ℝ) (↑(↑(a n) : ℤ) : ℝ) (↑(b n) : ℝ)]
  by
    all_goals try wd_eventually
    wd_pointwise
    all_goals try wd_conds]
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

/--
Is $2^n$ an example of an irrationality sequence? Kovač and Tao proved that it is not [KoTa24]

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series. arXiv:2406.17593 (2024).
-/
@[category research solved, AMS 11]
theorem erdos_264.parts.i : ¬IsIrrationalitySequence (2 ^ ·) := by sorry

#well_defined_obligations erdos_264.parts.i
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | (rename_i n
       intro h0
       exact ‹0 ∉ Set.range fun n ↦ _ + _› ⟨n, by exact_mod_cast h0⟩)
    -- sorry: `b` is bounded and `2 ^ n` grows geometrically, so the series converges.
    | sorry
  ] erdos_264.parts.i

/--
Is $n!$ an example of an irrationality sequence?
-/
@[category research open, AMS 11]
theorem erdos_264.parts.ii : answer(sorry) ↔ IsIrrationalitySequence Nat.factorial := by sorry

#well_defined_obligations erdos_264.parts.ii
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | (rename_i n
       intro h0
       exact ‹0 ∉ Set.range fun n ↦ _ + _› ⟨n, by exact_mod_cast h0⟩)
    -- sorry: `b` is bounded and `n!` grows faster than `2 ^ n`, so the series converges.
    | sorry
  ] erdos_264.parts.ii

/--
One example is $2^{2^n}$.
-/
@[category research solved, AMS 11]
theorem erdos_264.variants.example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n)) := by sorry

#well_defined_obligations erdos_264.variants.example
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | (rename_i n
       intro h0
       exact ‹0 ∉ Set.range fun n ↦ _ + _› ⟨n, by exact_mod_cast h0⟩)
    -- sorry: `b` is bounded and `2 ^ 2 ^ n` grows doubly exponentially, so the series converges.
    | sorry
  ] erdos_264.variants.example

/--
Kovač and Tao [KoTa24] generally proved that any strictly increasing sequence of positive integers
$a_n$ such that $\sum \frac{1}{a_n}$ converges and
$$
  \liminf_{n \to \infty} (a_n^2 \sum_{k > n} \frac{1}{a_k^2}) > 0
$$
is not an irrationality sequence.

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series. arXiv:2406.17593 (2024).
-/
@[category research solved, AMS 11]
theorem erdos_264.variants.ko_tao_neg {a : ℕ → ℕ} (h₁ : StrictMono a) (h₂ : 0 ∉ Set.range a)
    (h₃ : Summable ((1 : ℝ) / a ·))
    (h₄ : ∃ C > 0, ∀ᶠ n in atTop, C ≤ a n ^ 2 * ∑' k : Set.Ioi n, (1 : ℝ) / a k ^ 2) :
    ¬IsIrrationalitySequence a := by
  sorry

#well_defined_obligations erdos_264.variants.ko_tao_neg
attribute [well_defined by all_goals try wd_eventually] erdos_264.variants.ko_tao_neg

/--
On the other hand, Kovač and Tao [KoTa24] do prove that for any function $F$ with
$\lim_{n \to \infty} \frac{F(n + 1)}{F(n)} = \infty$ there exists such an irrationality sequence with $a_n \sim F(n)$.

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series. arXiv:2406.17593 (2024).
-/
@[category research solved, AMS 11]
theorem erdos_264.variants.ko_tao_pos {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    ∃ a : ℕ → ℕ, IsIrrationalitySequence a ∧ (fun n ↦ (a n : ℝ)) ~[atTop] fun n ↦ (F n : ℝ) := by
  sorry

#well_defined_obligations erdos_264.variants.ko_tao_pos
attribute [well_defined by all_goals try wd_eventually] erdos_264.variants.ko_tao_pos

end Erdos264
