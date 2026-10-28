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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/340.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 340

*Reference:* [erdosproblems.com/340](https://www.erdosproblems.com/340)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/340.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Finset
open scoped Real Pointwise

namespace Erdos340

@[category test, AMS 5]
theorem greedySidon_go_singleton_two : (greedySidon.go {1} (by simp [IsSidon]) 2).val = 2 := by
  norm_num [greedySidon, greedySidon.aux, greedySidon.go, Nat.find_eq_iff, IsSidon]
  lia

@[category test, AMS 5]
theorem greedySidon_go_pair_three : (greedySidon.go {1, 2} (by simp [IsSidon]) 3).val = 4 := by
  norm_num [greedySidon, greedySidon.aux, greedySidon.go, Nat.find_eq_iff, IsSidon]
  lia

@[category test, AMS 5]
theorem greedySidon_zero : greedySidon 0 = 1 := rfl

@[category test, AMS 5]
theorem greedySidon_one : greedySidon 1 = 2 := by
  simp [greedySidon, greedySidon.aux, greedySidon.go]
  norm_num [Nat.find_eq_iff, IsSidon]
  lia

@[category test, AMS 5]
theorem greedySidon_two : greedySidon 2 = 4 := by
  sorry --this was previously proven using `native_decide`

@[category test, AMS 5]
theorem greedySidon_three : greedySidon 3 = 8 := by
  sorry --this was previously proven using `native_decide`
@[category test, AMS 5]
theorem greedySidon_four : greedySidon 4 = 13 := by
  sorry --this was previously proven using `native_decide`

@[category test, AMS 5]
theorem greedySidon_five : greedySidon 5 = 21 := by
  sorry --this was previously proven using `native_decide`

@[category test, AMS 5]
theorem greedySidon_ten : greedySidon 10 = 97 := by
  sorry --this was previously proven using `native_decide`

/--
Let $A = \{1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, \ldots\}$ be the greedy Sidon sequence:
we begin with $1$ and iteratively include the next smallest integer that preserves the
Sidon property (i.e. there are no non-trivial solutions to $a + b = c + d$). What is the
order of growth of $A$? Is it true that $|A \cap \{1, \ldots, N\}| \gg N^{1/2 - \varepsilon}$
for all $\varepsilon > 0$ and large $N$?
-/
@[category research open, AMS 5]
theorem erdos_340 (ε : ℝ) (hε : ε > 0) :
    (fun n : ℕ ↦ √n / n ^ ε) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
  sorry

#well_defined_obligations erdos_340
attribute [well_defined by all_goals try wd_eventually] erdos_340

/--
Let $A = \{1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, \ldots\}$ be the greedy Sidon sequence:
we begin with $1$ and iteratively include the next smallest integer that preserves the
Sidon property (i.e. there are no non-trivial solutions to $a + b = c + d$). What is the
order of growth of $A$? Is it true that $|A \cap \{1, \ldots, N\}| \gg N^{1/2 - \varepsilon}$
for all $\varepsilon > 0$ and large $N$?
-/
@[category research open, AMS 5]
theorem erdos_340.variants.isTheta (ε : ℝ) (hε : ε > 0) :
    (fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ)) =Θ[atTop]
      (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_340.variants.isTheta
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals wd_lt_tactics
  ] erdos_340.variants.isTheta

/--
It is trivial that this sequence grows at least like $\gg N^{1/3}$.
-/
@[category textbook, AMS 5]
theorem erdos_340.variants.third (ε : ℝ) (hε : ε > 0) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
  sorry

#well_defined_obligations erdos_340.variants.third
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals wd_lt_tactics
  ] erdos_340.variants.third

/--
Erdős and Graham [ErGr80] also asked about the difference set $A - A$ and whether this has
positive density.

[ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
theory. Monographies de L'Enseignement Mathematique (1980).
-/
@[category research open, AMS 5]
theorem erdos_340.variants.sub_hasPosDensity :
    Set.HasPosDensity (Set.range greedySidon - Set.range greedySidon) := by
  sorry

#well_defined_obligations erdos_340.variants.sub_hasPosDensity
attribute [well_defined] erdos_340.variants.sub_hasPosDensity

/--
Erdős and Graham [ErGr80] also asked about the difference set $A - A$ and whether this
contains $22$, which it does.

[ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
theory. Monographies de L'Enseignement Mathematique (1980).
-/
@[category research solved, AMS 5]
theorem erdos_340.variants._22_mem_sub :
    22 ∈ Set.range greedySidon - Set.range greedySidon := by
  sorry --this was previously proven using `native_decide`

#well_defined_obligations erdos_340.variants._22_mem_sub
attribute [well_defined] erdos_340.variants._22_mem_sub

/--
The smallest integer which is unknown to be in $A - A$ is $33$.
 -/
@[category research open, AMS 5]
theorem erdos_340.variants._33_mem_sub : answer(sorry) ↔
    33 ∈ Set.range greedySidon - Set.range greedySidon := by
  sorry

#well_defined_obligations erdos_340.variants._33_mem_sub
attribute [well_defined] erdos_340.variants._33_mem_sub

-- Formalisation note: there is some slight ambiguity in the meaning of
-- "almost all" so we provide two variants for "all but finitely many"
-- and "outside of a set of density zero"; there may be other reasonable
-- interpretations
/--
It may be true that all or almost all integers are in $A - A$.
-/
@[category research open, AMS 5]
theorem erdos_340.variants.cofinite_sub : answer(sorry) ↔
    ∀ᶠ n in cofinite, n ∈ Set.range greedySidon - Set.range greedySidon := by
  sorry

#well_defined_obligations erdos_340.variants.cofinite_sub
attribute [well_defined] erdos_340.variants.cofinite_sub

/--
It may be true that all or almost all integers are in $A - A$.
-/
@[category research open, AMS 5]
theorem erdos_340.variants.co_density_zero_sub : answer(sorry) ↔
    ∃ S : Set ℕ, S.HasDensity 0 ∧ ∀ n ∈ Sᶜ, n ∈ Set.range greedySidon - Set.range greedySidon := by
  sorry

#well_defined_obligations erdos_340.variants.co_density_zero_sub
attribute [well_defined] erdos_340.variants.co_density_zero_sub

end Erdos340
