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

-- port: ported from `old/benchmark/FormalConjectures/GreensOpenProblems/24.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Green's Open Problem 24

References:
- [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.24)
- [Aa19] Aaronson, James. "Maximising the number of solutions to a linear equation in a set of integers."
  Bulletin of the London Mathematical Society 51.4 (2019): 577-594.
- [HaL28] Hardy, G. H., and J. E. Littlewood. "Notes on the theory of series (VIII): an inequality."
  Journal of the London Mathematical Society 1.2 (1928): 105-110.
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/24.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open Filter

namespace Green24

/--
The maximum number of $\lbrace 0,1,3 \rbrace$ affine translates that a set of size $n$ can
contain.
-/
-- The image of `range n` is a candidate, and every count is at most `n ^ 2`.
-- port: proof of the old `well_defined_iff … if []`.
@[well_defined by
  all_goals first
    | exact ⟨_, (Finset.range n).image Int.ofNat, by
        rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩
    | (refine ⟨n ^ 2, ?_⟩
       rintro k ⟨A, hA, rfl⟩
       apply le_trans (Finset.card_filter_le _ _)
       rw [Finset.card_product, hA, pow_two])]
noncomputable def max013AffineTranslates (n : ℕ) : ℕ :=
  sSup { k |
    ∃ A : Finset ℤ,
      A.card = n ∧
      -- Iterate over (x,y) = (a, a + d) in A × A (x ≠ y), and check if a + 3d = x + 3(y - x) ∈ A
      k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card
  }

/--
If $A$ is a set of $n$ integers, what is the maximum number of affine translates of the set
$\lbrace 0,1,3 \rbrace$ that $A$ can contain?

Conjectured in [Aa19] p.579: $\left(\frac{1}{3} + o(1)\right) n^2$.
-/
@[category research open, AMS 5 11]
theorem green_24 : ∀ n, max013AffineTranslates n = (answer(sorry) : ℕ → ℕ) n := by
  sorry

#well_defined_obligations green_24
attribute [well_defined] green_24

/-  A collection of associated bounds and conjectured values. -/

namespace variants


/-- From [Aa19] p.577: the trivial upper bound is $n^2$ (non asymptotic). -/
@[category research solved, AMS 5 11]
theorem upper_trivial {n : ℕ} : max013AffineTranslates n ≤ n ^ 2 := by
  apply csSup_le
  · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
  · rintro k ⟨A, hA, rfl⟩
    apply le_trans (Finset.card_filter_le _ _)
    rw [Finset.card_product, hA, pow_two]

#well_defined_obligations upper_trivial
attribute [well_defined] upper_trivial

-- port: the two obligations of `gamma` besides the junk, as lemmas.
/-- The ratio defining `gamma` is bounded above by `1` (`upper_trivial`). -/
theorem ratio_isBoundedUnder :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (max013AffineTranslates n : ℝ) / ((n : ℝ)^2)) :=
  isBoundedUnder_of ⟨1, fun _ => div_le_one_of_le₀ (by exact_mod_cast upper_trivial)
    (by positivity)⟩

/-- The ratio defining `gamma` is nonnegative, so its `limsup` is cobounded. -/
theorem ratio_isCoboundedUnder :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (max013AffineTranslates n : ℝ) / ((n : ℝ)^2)) :=
  isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity

-- junk, benign: `max013AffineTranslates n / n ^ 2` divides by `0` at `n = 0`, invisible to
-- `limsup … atTop` (old: reported at `upper_HL`, `lower_HL` and `conjecture`, which pass now);
-- the ratio lies in `[0, 1]`, so the `limsup` is bounded (proved).
/-- The asymptotic constant $\gamma$ defined in [Aa19] p.579. -/
@[well_defined by all_goals try first | exact ratio_isBoundedUnder | exact ratio_isCoboundedUnder]
noncomputable def gamma : ℝ :=
  limsup (fun n : ℕ => (max013AffineTranslates n : ℝ) / ((n : ℝ)^2)) atTop

/-- Asymptotic upper bound (1.2) in [Aa19]. Named after Hardy and Littlewood [HaL28]. -/
@[category research solved, AMS 5 11]
theorem upper_HL : gamma ≤ 3/4 := by
  sorry

-- port: passes in new; old: `junk, benign` through `gamma`, whose junk is now reported (and
-- triaged) at `gamma` itself.
#well_defined_obligations upper_HL
attribute [well_defined] upper_HL

/-- Asymptotic lower bound (1.2) in [Aa19]. Named after Hardy and Littlewood [HaL28]. -/
@[category research solved, AMS 5 11]
theorem lower_HL : gamma ≥ 1/12 := by
  sorry

-- port: passes in new; old: `junk, benign` through `gamma`, whose junk is now reported (and
-- triaged) at `gamma` itself.
#well_defined_obligations lower_HL
attribute [well_defined] lower_HL

/-- Conjecture p.579 in [Aa19]: $\left(\frac{1}{3} + o(1)\right) n^2$. -/
@[category research open, AMS 5 11]
theorem conjecture : gamma = 1/3 := by
  sorry

-- port: passes in new; old: `junk, benign` through `gamma`, whose junk is now reported (and
-- triaged) at `gamma` itself.
#well_defined_obligations conjecture
attribute [well_defined] conjecture

end variants

end Green24
