/-
Copyright 2026 The Formal Conjectures Authors.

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

-- port: ported from `Archive/benchmark/FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_8.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Bugeaud Collection of Conjectures and Open Questions: $p$-adic Littlewood Conjecture

This is the $p$-adic analogue of the Littlewood conjecture, posed by de Mathan and
Teulié. A liminf-based formulation also appears in the file
`FormalConjectures/Wikipedia/LittlewoodConjecture.lean` as `padic_littlewood_conjecture`.

*References:*
  - [Bug12] Bugeaud, Yann. "Distribution modulo one and Diophantine approximation."
    Vol. 193. Cambridge University Press, 2012. Chapter 10.
  - [dMT04] de Mathan, Bernard, and Olivier Teulié. "Problèmes diophantiens simultanés."
    Monatshefte für Mathematik 143.3 (2004): 229-245.
  - [EK07] Einsiedler, Manfred, and Dmitry Kleinbock. "Measure rigidity and $p$-adic
    Littlewood-type problems." Compositio Mathematica 143.3 (2007): 689-702.
-/

/-! Mirrored from `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_8.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Books/RESULTS.md` for the triage. -/

namespace Bugeaud08

/--
Problem 10.8 ($p$-adic Littlewood conjecture). For every real number $\xi$ and
every prime number $p$,
$$\inf_{q \ge 1} q \cdot \lVert q \xi \rVert \cdot |q|_p = 0,$$
where $\lVert \cdot \rVert$ denotes the distance to the nearest integer and
$|\cdot|_p$ denotes the $p$-adic absolute value. Posed by de Mathan and
Teulié [dMT04].
-/
@[category research open, AMS 11]
theorem problem_10_8 (ξ : ℝ) (p : ℕ) (hp : p.Prime) :
    sInf {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧
      x = q * padicNorm p q * distToNearestInt (q * ξ)} = 0 := by
  sorry

#well_defined_obligations problem_10_8
attribute [well_defined by
  all_goals first
    | exact ⟨_, 1, le_rfl, rfl⟩
    | exact ⟨0, by rintro _ ⟨q, -, rfl⟩; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by exact_mod_cast padicNorm.nonneg _)) (distToNearestInt_nonneg _)⟩
  ] problem_10_8

/--
The quadratic case of Problem 10.8. de Mathan and Teulié [dMT04] solved the
$p$-adic Littlewood conjecture for quadratic real numbers.
-/
@[category research solved, AMS 11]
theorem problem_10_8.variants.quadratic (ξ : ℝ) (p : ℕ) (hp : p.Prime)
    (hξ : (minpoly ℚ ξ).natDegree = 2) :
    sInf {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧
      x = q * padicNorm p q * distToNearestInt (q * ξ)} = 0 := by
  sorry

-- junk, self-refuting: `minpoly ℚ ξ = 0` for transcendental `ξ`, whose `natDegree` `0` falsifies
-- `hξ`.
#well_defined_obligations problem_10_8.variants.quadratic
attribute [well_defined by
  all_goals try first
    | exact ⟨_, 1, le_rfl, rfl⟩
    | exact ⟨0, by rintro _ ⟨q, -, rfl⟩; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by exact_mod_cast padicNorm.nonneg _)) (distToNearestInt_nonneg _)⟩
  ] problem_10_8.variants.quadratic

/--
The exceptional set for Problem 10.8 has Hausdorff dimension zero (Einsiedler
and Kleinbock [EK07].
-/
@[category research solved, AMS 11]
theorem problem_10_8.variants.exceptional_set_dimH_zero (p : ℕ) (hp : p.Prime) :
    dimH {ξ : ℝ | Filter.atTop.liminf
      (fun q : ℕ ↦ q * padicNorm p q * distToNearestInt (q * ξ)) ≠ 0} = 0 := by
  sorry

#well_defined_obligations problem_10_8.variants.exceptional_set_dimH_zero
-- `q · |q|_p = 1` at `q = p ^ N`, so the sequence is frequently `≤ 1 / 2` (cobounded).
attribute [well_defined by
  · exact Filter.isBoundedUnder_of ⟨0, fun q => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by exact_mod_cast padicNorm.nonneg _)) (distToNearestInt_nonneg _)⟩
  · have := Fact.mk hp
    refine Filter.IsCobounded.of_frequently_le (l := 1) ?_
    rw [Filter.frequently_map]
    refine Filter.frequently_atTop.2 fun N => ⟨p ^ N, (Nat.lt_pow_self hp.one_lt).le, ?_⟩
    have h1 : ((p ^ N : ℕ) : ℝ) * (padicNorm p ((p ^ N : ℕ) : ℚ) : ℝ) = 1 := by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [Nat.cast_pow, Nat.cast_pow, padicNorm.eq_zpow_of_nonzero (pow_ne_zero _ hp0),
        padicValRat.pow, padicValRat.self hp.one_lt]
      push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by exact_mod_cast hp.ne_zero)]
      simp
    rw [h1, one_mul]
    exact (abs_sub_round _).trans (by norm_num)
  ] problem_10_8.variants.exceptional_set_dimH_zero

end Bugeaud08
