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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/730.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false



/-!
# Erdős Problem 730

*References:*
  - [erdosproblems.com/730](https://www.erdosproblems.com/730)
  - [A129515](https://oeis.org/A129515)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/730.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos730

@[well_defined]
abbrev S :=
  {(n, m) : ℕ × ℕ | n < m ∧ n.centralBinom.primeFactors = m.centralBinom.primeFactors}

-- Central binomial coefficients are positive.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff : S if [] := by
-- |   wd_unfold; simp [Nat.centralBinom_ne_zero]


/--
Are there infinitely many pairs of integers $n < m$ such that $\binom{2n}{n}$
and $\binom{2m}{m}$ have the same set of prime divisors?
-/
@[category research open, AMS 11]
theorem erdos_730 : answer(sorry) ↔ S.Infinite := by
  sorry

#well_defined_obligations erdos_730
attribute [well_defined] erdos_730

/--
For example, $(87,88)$ and $(607,608)$ are such pairs.
-/
@[category textbook, AMS 11]
theorem erdos_730.variants.explicit_pairs :
    {(87, 88), (607, 608)} ⊆ S := by
  rintro _ (rfl | rfl) <;> refine ⟨by decide, ?_⟩
  all_goals
    simp only [Nat.centralBinom, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

#well_defined_obligations erdos_730.variants.explicit_pairs
attribute [well_defined] erdos_730.variants.explicit_pairs

/--
There are examples where $(n, m) ∈ S$ with $m ≠ n + 1$.

(Found by AlphaProof, although it was implicit already in [A129515])
-/
@[category research solved, AMS 11]
theorem erdos_730.variants.delta_ne_one : ∃ (n m : ℕ), (n, m) ∈ S ∧ m ≠ n + 1 := by
  dsimp [S]
  use 10003
  use 10005
  norm_num [Finset.ext_iff, Nat.choose_eq_zero_iff, Nat.centralBinom]
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  intro p hp
  constructor
  all_goals exact fun h' => or_self_iff.1 (hp.dvd_mul.1 (
    h'.trans (by refine' of_decide_eq_true (by constructor : _ = ↑_))))

#well_defined_obligations erdos_730.variants.delta_ne_one
attribute [well_defined] erdos_730.variants.delta_ne_one


end Erdos730
