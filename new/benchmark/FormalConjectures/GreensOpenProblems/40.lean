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

-- port: ported from `old/benchmark/FormalConjectures/GreensOpenProblems/40.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 40

*References:*
- [Gr24] [Ben Green's Open Problem 40](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.40)
- [Da90] Davydov, Alexander Abramovich. "Construction of linear covering codes."
  Problemy Peredachi Informatsii 26.4 (1990): 38-55.
- [CHL97] Cohen, G., Honkala, I., Litsyn, S., & Lobstein, A. (1997). Covering codes (Vol. 54). Elsevier.
- [St94] R. Struik, Covering codes, PhD Thesis, Eindhoven University of Technology, the Netherlands, 106 pp, 1994.

-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/40.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open Filter Topology Fintype
open scoped ENNReal Pointwise

namespace Green40


/-- The Hamming ball of radius $r$ in $\mathbb{F}_2^n$. -/
@[well_defined]
def hammingBall (n r : ℕ) : Set (𝔽₂ n) :=
  {x | hammingNorm x ≤ r}

/-- $V$ is a covering subspace of $\mathbb{F}_2^n$ by $H(r)$ if $V + H(r) = \mathbb{F}_2^n$. -/
@[well_defined]
def IsCoveringSubspace (n r : ℕ) (V : Submodule (ZMod 2) (𝔽₂ n)) : Prop :=
  (V : Set (𝔽₂ n)) + hammingBall n r = Set.univ

/-- The minimal covering density over all covering subspaces for a given n and r.
    We compute in `ℝ≥0∞` (ENNReal) to gracefully handle any potential divergence. -/
@[well_defined]
noncomputable def minDensity (n r : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Submodule (ZMod 2) (𝔽₂ n)) (_ : IsCoveringSubspace n r V),
    (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)

-- Subsets of the finite space `𝔽₂ n` are finite, and `2 ^ n ≠ 0, ∞` in `ℝ≥0∞`.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (n r : ℕ) : minDensity n r if [] := by
-- |   intro n r; wd_unfold; simp only [iff_true]
-- |   exact ⟨fun _ _ => inferInstance, fun _ _ => inferInstance, fun _ _ _ => by simp,
-- |     fun _ _ _ => by simp⟩

/--
Let $f(r)$ be the smallest constant such that there exists an infinite sequence of $n$'s together
with subspaces $V_n \leq \mathbb{F}_2^n$ with $V_n + H(r) = \mathbb{F}_2^n$ and
$|V_n| = \left(f(r) + o(1)\right) \frac{2^n}{|H(r)|}$.
-/
@[well_defined]
noncomputable def f (r : ℕ) : ℝ≥0∞ :=
  liminf (fun n ↦ minDensity n r) atTop

/-- Does $f(r) \to \infty$? [Gr24]-/
@[category research open, AMS 5 94]
theorem green_40 : answer(sorry) ↔ Tendsto f atTop (𝓝 ⊤) := by
  sorry

#well_defined_obligations green_40
attribute [well_defined] green_40

/-- The only value known is $f(1) = 1$, which follows from the existence of the Hamming code [Gr24]. -/
@[category research solved, AMS 5 94]
theorem green_40.sanity_f_one : f 1 = 1 := by
  sorry

#well_defined_obligations green_40.sanity_f_one
attribute [well_defined] green_40.sanity_f_one

/-- $f(r) \le r^r / r! \sim e^r$ [Gr24]. -/
@[category research solved, AMS 5 94]
theorem green_40.upper_bound (r : ℕ) : f r ≤ (r ^ r : ℝ≥0∞) / (r.factorial : ℝ≥0∞) := by
  sorry

#well_defined_obligations green_40.upper_bound
attribute [well_defined by
  all_goals first
    | (intro; exact_mod_cast r.factorial_ne_zero)
    | (intro; exact ENNReal.natCast_ne_top _)
  ] green_40.upper_bound

/-- The possibility that f(r) = 1 for all r has not been ruled out [Gr24] -/
@[category research open, AMS 5 94]
theorem green_40.f_eq_one_for_all : answer(sorry) ↔ ∀ r, f r = 1 := by
  sorry

#well_defined_obligations green_40.f_eq_one_for_all
attribute [well_defined] green_40.f_eq_one_for_all

/-- It is not known whether f(2) = 1 [Gr24] -/
@[category research open, AMS 5 94]
theorem green_40.f_two_eq_one : answer(sorry) ↔ f 2 = 1 := by
  sorry

#well_defined_obligations green_40.f_two_eq_one
attribute [well_defined] green_40.f_two_eq_one

/-- The best-known upper bound for $f(2)$ is $1.4238$ [CHL97]. -/
@[category research solved, AMS 5 94]
theorem green_40.upper_bound_f_two : f 2 ≤ (1.4238 : ℝ≥0∞) := by
  sorry

#well_defined_obligations green_40.upper_bound_f_two
attribute [well_defined] green_40.upper_bound_f_two

-- %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
-- Variant with arbitrary subsets
-- %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

@[well_defined]
def hammingBallFinset (n r : ℕ) : Finset (𝔽₂ n) :=
  Finset.univ.filter (fun x => hammingNorm x ≤ r)

@[well_defined if [well_defined% (Green40.hammingBallFinset n r)]
  by all_goals try wd_conds]
def IsCoveringFinset (n r : ℕ) (V : Finset (𝔽₂ n)) : Prop :=
  V + hammingBallFinset n r = Finset.univ

@[well_defined]
noncomputable def minDensityFinset (n r : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Finset (𝔽₂ n)) (_ : IsCoveringFinset n r V),
    (V.card : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)

-- As for `minDensity`.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (n r : ℕ) : minDensityFinset n r if [] := by
-- |   intro n r; wd_unfold; simp only [iff_true]
-- |   exact ⟨fun _ => by simp, fun _ _ => inferInstance, fun _ _ _ => by simp,
-- |     fun _ _ _ => by simp⟩

@[well_defined]
noncomputable def f_tilde (r : ℕ) : ℝ≥0∞ :=
  liminf (fun n ↦ minDensityFinset n r) atTop

/-- Does $\tilde{f}(r) \to \infty$? [Gr24] -/
@[category research open, AMS 5 94]
theorem green_40.variants.arbitrary_subsets : answer(sorry) ↔ Tendsto f_tilde atTop (𝓝 ⊤) := by
  sorry

#well_defined_obligations green_40.variants.arbitrary_subsets
attribute [well_defined] green_40.variants.arbitrary_subsets

/-- It is known that $\tilde{f}(2) = 1$ [St94]. -/
@[category research solved, AMS 5 94]
theorem green_40.variants.arbitrary_subsets_sanity_f_tilde_two : f_tilde 2 = 1 := by
  sorry

#well_defined_obligations green_40.variants.arbitrary_subsets_sanity_f_tilde_two
attribute [well_defined] green_40.variants.arbitrary_subsets_sanity_f_tilde_two

/-- We evidently have $\tilde{f}(r) \le f(r)$ [Gr24]. -/
@[category research solved, AMS 5 94]
theorem green_40.f_tilde_le_f (r : ℕ) : f_tilde r ≤ f r := by
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
  refine le_iInf₂ fun V hV => ?_
  have hfin : (V : Set (𝔽₂ n)).Finite := Set.toFinite _
  have hcov : IsCoveringFinset n r hfin.toFinset := by
    unfold IsCoveringFinset
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx : x ∈ (V : Set (𝔽₂ n)) + hammingBall n r := hV ▸ Set.mem_univ x
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    exact Finset.mem_add.mpr
      ⟨a, hfin.mem_toFinset.mpr ha, b, by simpa [hammingBallFinset, hammingBall] using hb, hab⟩
  have hcard : (hfin.toFinset.card : ℝ≥0∞) = (Nat.card V : ℝ≥0∞) := by
    have h : Nat.card V = hfin.toFinset.card := by
      rw [show Nat.card V = Nat.card (V : Set (𝔽₂ n)) from rfl, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hfin]
    exact_mod_cast congrArg Nat.cast h.symm
  calc minDensityFinset n r
      ≤ (hfin.toFinset.card : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) /
          (2 ^ n : ℝ≥0∞) :=
        iInf₂_le hfin.toFinset hcov
    _ = (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) /
          (2 ^ n : ℝ≥0∞) := by
        rw [hcard]

#well_defined_obligations green_40.f_tilde_le_f
attribute [well_defined] green_40.f_tilde_le_f

-- %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
-- Variant for all n
-- %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

@[well_defined]
noncomputable def f_all (r : ℕ) : ℝ≥0∞ :=
  limsup (fun n ↦ minDensity n r) atTop

/-- Does $f_{\text{all}}(r) \to \infty$? [Gr24]

The target filter is `𝓝 ⊤`, as in `green_40` and `green_40.variants.arbitrary_subsets`. On
`ℝ≥0∞`, `atTop` is the principal ultrafilter at `⊤`, so `Tendsto f_all atTop atTop` would say
that `f_all r = ⊤` for all large `r` rather than that `f_all r → ∞`. -/
@[category research open, AMS 5 94]
theorem green_40.variants.all_n : answer(sorry) ↔ Tendsto f_all atTop (𝓝 ⊤) := by
  sorry

#well_defined_obligations green_40.variants.all_n
attribute [well_defined] green_40.variants.all_n

end Green40
