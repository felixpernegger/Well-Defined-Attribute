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

-- port: ported from `Archive/benchmark/FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_9.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!
# Bugeaud Collection of Conjectures and Open Questions: Mahler's Z-numbers

See also FormalConjectures/Wikipedia/Mahler32.lean.

*References:*
  - [Bug12] Bugeaud, Yann. "Distribution modulo one and Diophantine approximation."
    Vol. 193. Cambridge University Press, 2012. Chapter 10.
  - [Mah68] Mahler, Kurt. "An unsolved problem on the powers of 3/2."
    Journal of the Australian Mathematical Society 8.2 (1968): 313-321.
  - [FLP95] Flatto, Leopold, Jeffrey C. Lagarias, and Andrew D. Pollington.
    "On the range of fractional parts $\{\xi(p/q)^n\}$."
    Acta Arithmetica 70.2 (1995): 125-147.
-/

/-! Mirrored from `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_9.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Books/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/Wikipedia/Mahler32.lean`, which the upstream file imports.

namespace Mahler32

/-- For a real number `α`, define `Ω(α)` as
$$
\Omega (\alpha )=\inf _{\theta > 0}\left({\limsup _{n\rightarrow \infty }\left\lbrace
{\theta \alpha ^{n}}\right\rbrace -\liminf _{n\rightarrow \infty }\left\lbrace {\theta \alpha ^{n}}\right\rbrace }\right).
$$
-/
@[well_defined if [∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsBoundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    ∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsCoboundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    ∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsBoundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≥ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    ∀ (x θ : ℝ), (0 : ℝ) < θ → Filter.IsCoboundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≥ x2) Filter.atTop fun (n : ℕ) ↦ Int.fract (θ * α ^ n),
    Set.Nonempty (α := ℝ) {x : ℝ | ∃ (θ : ℝ) (_ : (0 : ℝ) < θ), HSub.hSub (α := ℝ) (Filter.limsup (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) (Filter.liminf (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) = x},
    BddBelow (α := ℝ) {x : ℝ | ∃ (θ : ℝ) (_ : (0 : ℝ) < θ), HSub.hSub (α := ℝ) (Filter.limsup (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) (Filter.liminf (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) Filter.atTop) = x}]
  by all_goals try wd_conds]
noncomputable def Ω (α : ℝ) : ℝ :=
  sInf {Filter.atTop.limsup (fun n ↦ Int.fract (θ * α ^ n))
    - Filter.atTop.liminf (fun n ↦ Int.fract (θ * α ^ n)) | (θ : ℝ) (_ : 0 < θ)}

/-- The **Mahler Conjecture** states that there are no Z-numbers. -/
@[category research open, AMS 11]
theorem mahler_conjecture (x : ℝ) (hx : IsZNumber x) : False := by
  sorry

/-- Mahler's conjecture would follow if `Ω(3/2)` exceeded `1/2`: a Z-number `x` has all
fractional parts `{x (3/2)^n}` below `1/2`, so `Ω(3/2) ≤ 1/2`. -/
@[category textbook, AMS 11]
theorem mahler_conjecture.variants.consequence (H : 1 / 2 < Ω (3 / 2)) :
    type_of% mahler_conjecture := by
  sorry

/-- Flatto, Lagarias and Pollington proved that for all rational `p/q > 1` in lowest terms with
`q ≥ 2`, we have `Ω(p/q) ≥ 1/p`: for every `θ > 0`, the limit points of `{θ (p/q)^n}` are not
contained in any interval of length less than `1/p`. -/
@[category research solved, AMS 11]
theorem mahler_conjecture.variants.flatto_lagarias_pollington (p q : ℕ) (hq : 1 < q)
    (hpq : p.Coprime q) (hpq' : q < p) : 1 / p ≤ Ω (p / q) := by
  sorry

end Mahler32

namespace Bugeaud09

/--
Problem 10.9. There are no real numbers $\xi$ such that $0 \le \{\xi (3/2)^n\} < 1/2$
for every positive integer $n$, i.e. no Z-number exists. Posed by Mahler [Mah68].
-/
@[category research open, AMS 11]
theorem problem_10_9 : type_of% Mahler32.mahler_conjecture := by
  sorry

#well_defined_obligations problem_10_9
attribute [well_defined] problem_10_9

/--
Sanity check: `1` is not a Z-number, since for `n = 1` we have
$\{1 \cdot (3/2)^1\} = \{3/2\} = 1/2 \not< 1/2$.
-/
@[category test, AMS 11]
theorem not_isZNumber_one : ¬ IsZNumber 1 := by
  rintro ⟨-, h⟩
  have h1 := h 1 le_rfl
  rw [pow_one, one_mul] at h1
  have hfr : Int.fract (3 / 2 : ℝ) = 1 / 2 := by rw [Int.fract]; norm_num [Int.floor_eq_iff]
  rw [hfr] at h1
  exact lt_irrefl _ h1

/--
Mahler [Mah68] proved that the set of Z-numbers has Lebesgue measure zero.
-/
@[category research solved, AMS 11]
theorem problem_10_9.variants.measure_zero :
    MeasureTheory.volume {ξ : ℝ | IsZNumber ξ} = 0 := by
  sorry

#well_defined_obligations problem_10_9.variants.measure_zero
attribute [well_defined] problem_10_9.variants.measure_zero

/--
Flatto, Lagarias, and Pollington [FLP95] proved that the set of Z-numbers has
Hausdorff dimension strictly less than $1$.
-/
@[category research solved, AMS 11]
theorem problem_10_9.variants.dimH_lt_one :
    dimH {ξ : ℝ | IsZNumber ξ} < 1 := by
  sorry

#well_defined_obligations problem_10_9.variants.dimH_lt_one
attribute [well_defined] problem_10_9.variants.dimH_lt_one

end Bugeaud09
