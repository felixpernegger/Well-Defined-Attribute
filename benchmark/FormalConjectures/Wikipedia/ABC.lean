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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/ABC.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# *abc* conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/ABC.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace ABC

/--
The radical of `n` denoted is the product of the distinct prime factors of `n`.
-/
@[well_defined if [n ≠ (0 : ℕ),
    ∀ (x : ℕ), n ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

@[category test, AMS 11]
theorem radical_16 : radical 16 = 2 := by
  have : Nat.primeFactors 16 = {2} := by
    rw [show 16 = 2 ^ 4 by decide, Nat.primeFactors_pow]
    · norm_num
    · decide
  norm_num [radical, this]

@[category test, AMS 11]
theorem radical_17 : radical 17 = 17 := by
  rw [radical, Nat.Prime.primeFactors (by norm_num), Finset.prod_singleton, id]

@[category test, AMS 11]
theorem radical_12 : radical 12 = 6 := by
  rw [radical, show 12 = 2^2 * 3 by rfl, Nat.primeFactors_mul (by norm_num)
    (by norm_num), Nat.primeFactors_pow _ (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  rfl

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
@[well_defined if [(0 : ℝ) < (↑c : ℝ),
    well_defined% (ABC.radical (a * b * c)),
    (0 : ℝ) < (↑(ABC.radical (a * b * c)) : ℝ),
    Real.log (↑(ABC.radical (a * b * c)) : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime positive integers, with `a + b = c`, such that `c > rad(abc)^(1+ε)`
-/
@[category research open, AMS 11]
theorem abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  sorry

#well_defined_obligations abc
attribute [well_defined by
  all_goals wd_leaves
  ] abc

/--
For every positive real number ε, there exists a constant `K_ε` such that for all triples (a, b, c) of coprime positive integers, with a + b = c we have `c < K_ε rad(abc)^(1+ε)`.
-/
@[category research open, AMS 11]
theorem abc.variants.lt_constant_mul (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  sorry

#well_defined_obligations abc.variants.lt_constant_mul
attribute [well_defined by
  all_goals wd_leaves
  ] abc.variants.lt_constant_mul

/--
For every positive real number ε, there exist only finitely many triples `(a, b, c)` of coprime positive integers with `a + b = c` such that `q(a, b, c) > 1 + ε`.
-/
@[category research open, AMS 11]
theorem abc.variants.quality (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  sorry

#well_defined_obligations abc.variants.quality
attribute [well_defined by
  -- sorry: `c > 0`, `abc ≠ 0` and `rad(abc) > 0` are immediate; `rad(abc) ≠ 1` because
  -- `rad(abc) = 1` forces `a = b = c = 1`, contradicting `a + b = c`.
  all_goals sorry
  ] abc.variants.quality

end ABC
