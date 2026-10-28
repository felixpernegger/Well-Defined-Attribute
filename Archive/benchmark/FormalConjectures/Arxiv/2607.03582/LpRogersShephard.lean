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
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Planar $L_p$-Rogers-Shephard, the equality case

*Reference:* [arxiv/2607.03582](https://arxiv.org/abs/2607.03582)
**$L_p$-Rogers-Shephard type inequalities for $L_p$-zonoids and symmetric bodies**
by *Matthieu Fradelizi, Auttawich Manui, Mark Meyer, Cheikh Saliou Ndiaye*

Corollary 29 bounds $|K \oplus_p -K|$ against $|K|$ for planar convex bodies with a centre of
symmetry containing the origin, and notes that parallelograms with a vertex at the origin
attain it. Conjecture 5 asks whether they are the only bodies that do.
-/

/-! Mirrored from `FormalConjectures/Arxiv/2607.03582/LpRogersShephard.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Arxiv/RESULTS.md` for the triage. -/

open MeasureTheory Real

open scoped EuclideanGeometry

namespace Arxiv.«2607.03582»

/-- The support function $h_K(u) = \sup_{x \in K} \langle x, u\rangle$. -/
@[well_defined for body]
noncomputable def supportFunction (K : Set ℝ²) (u : ℝ²) : ℝ := ⨆ x : K, inner ℝ (x : ℝ²) u

/-- The Firey $L_p$-sum $K \oplus_p L$, equation (4) of the source: the body whose support
function is $(h_K^p + h_L^p)^{1/p}$.

The source defines it by that support function, which needs both bodies to contain the origin.
Here it is the intersection of the halfspaces the support function cuts out, which agrees with
the source's set on the bodies the statements below quantify over and needs no separate
existence argument. -/
@[well_defined for body]
noncomputable def lpSum (p : ℝ) (K L : Set ℝ²) : Set ℝ² :=
  {x | ∀ u : ℝ², inner ℝ x u ≤ (supportFunction K u ^ p + supportFunction L u ^ p) ^ (1 / p)}

/-- $K$ has a centre of symmetry: some $c$ with $K$ invariant under reflection in $c$. -/
@[well_defined for body]
def HasCentreOfSymmetry (K : Set ℝ²) : Prop := ∃ c : ℝ², ∀ x, x ∈ K ↔ (2 • c - x) ∈ K

/-- The constant of Corollary 29, $\frac{2\Gamma(1+1/q)^2}{\Gamma(1+2/q)} + 2$. -/
@[well_defined for body]
noncomputable def rsConstant (q : ℝ) : ℝ :=
  2 * Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) + 2

/-- $K$ is a parallelogram with a vertex at the origin: the convex hull of $0$, $a$, $b$ and
$a + b$ for linearly independent $a$, $b$. -/
@[well_defined for body]
def IsParallelogramAtOrigin (K : Set ℝ²) : Prop :=
  ∃ a b : ℝ², LinearIndependent ℝ ![a, b] ∧ K = convexHull ℝ {0, a, b, a + b}

/-- The obligations of `lpSum p K L` hold for bounded `K`, `L` containing the origin and
`p > 0`: the support functions are then finite and nonnegative. -/
@[category API, AMS 52]
lemma lpSum_wellDefinedAt {p : ℝ} {K L : Set ℝ²} (hp : 0 < p) (hK : Bornology.IsBounded K)
    (hL : Bornology.IsBounded L) (hK0 : (0 : ℝ²) ∈ K) (hL0 : (0 : ℝ²) ∈ L) :
    lpSum.WellDefinedAt p K L := by
  have key : ∀ M : Set ℝ², Bornology.IsBounded M → (0 : ℝ²) ∈ M → ∀ u,
      supportFunction.WellDefinedAt M u ∧ 0 ≤ supportFunction M u := by
    intro M hM hM0 u
    obtain ⟨C, hC⟩ := hM.exists_norm_le
    have hbdd : BddAbove (Set.range fun x : M => inner ℝ (x : ℝ²) u) :=
      ⟨C * ‖u‖, by
        rintro _ ⟨x, rfl⟩
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hC x x.2) (norm_nonneg _))⟩
    refine ⟨⟨fun _ _ _ => trivial, ⟨⟨0, hM0⟩⟩, hbdd⟩, ?_⟩
    have := le_ciSup hbdd ⟨0, hM0⟩
    simpa [supportFunction] using this
  wd_unfold
  refine ⟨fun _ _ _ _ => trivial, fun _ u => (key K hK hK0 u).1, fun _ u => (key K hK hK0 u).2,
    fun _ _ _ => hp.le, fun _ u => (key L hL hL0 u).1, fun _ u => (key L hL hL0 u).2,
    fun _ _ _ => hp.le, fun _ _ => hp.ne', fun _ u => ?_, fun _ _ _ => hp.ne',
    fun _ _ _ => by positivity⟩
  have := (key K hK hK0 u).2
  have := (key L hL hL0 u).2
  positivity

/-- The obligations of `rsConstant q` (and `0 ≤ rsConstant q`) hold for the Hölder conjugate `q`
of some `p > 1`, as then `q > 0`. -/
@[category API, AMS 52]
lemma rsConstant_wellDefinedAt {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    rsConstant.WellDefinedAt q ∧ 0 ≤ rsConstant q := by
  have h1 : 0 < 1 / q := by
    have := one_div_lt_one_div_of_lt one_pos hp
    linarith
  have hq0 : 0 < q := one_div_pos.1 h1
  have h2 : 0 < 1 + 2 / q := by positivity
  have hG := Real.Gamma_pos_of_pos h2
  wd_unfold
  refine ⟨⟨hq0.ne', fun _ => hq0.ne', fun n => ne_of_gt ?_, fun n => ne_of_gt ?_, hG.ne'⟩, ?_⟩
  · have := Nat.cast_nonneg (α := ℝ) n; linarith
  · have := Nat.cast_nonneg (α := ℝ) n; linarith
  · unfold rsConstant
    exact add_nonneg (div_nonneg (by positivity) hG.le) (by norm_num)

/--
**Corollary 29 (Fradelizi-Manui-Meyer-Ndiaye, 2026).** For a planar convex body $K$ with a
centre of symmetry containing the origin and $p > 1$,
$$|K \oplus_p -K| \leq \left(\frac{2\Gamma(1+1/q)^2}{\Gamma(1+2/q)} + 2\right)|K|,$$
where $q$ is the Hölder conjugate of $p$.
-/
@[category research solved, AMS 52]
theorem volume_lpSum_le (K : Set ℝ²) (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hsym : HasCentreOfSymmetry K) (h0 : (0 : ℝ²) ∈ K)
    (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) ≤ ENNReal.ofReal (rsConstant q) * volume K := by
  sorry

-- junk, self-refuting: `1 / q` at `q = 0` in `hq` leaves `1 / p = 1`, which `hp : 1 < p` refutes.
#well_defined_obligations volume_lpSum_le
prove_well_defined volume_lpSum_le by
  all_goals try first
    | exact lpSum_wellDefinedAt (by linarith) ‹IsCompact _›.isBounded ‹IsCompact _›.neg.isBounded
        ‹(0 : ℝ²) ∈ _› (by simpa using ‹(0 : ℝ²) ∈ _›)
    | exact (rsConstant_wellDefinedAt ‹(1 : ℝ) < _› ‹1 / (_ : ℝ) + 1 / _ = 1›).1
    | exact (rsConstant_wellDefinedAt ‹(1 : ℝ) < _› ‹1 / (_ : ℝ) + 1 / _ = 1›).2

/--
Parallelograms with a vertex at the origin attain the bound, which is the sharpness half of
Corollary 29.
-/
@[category research solved, AMS 52]
theorem volume_lpSum_eq_of_isParallelogramAtOrigin (K : Set ℝ²)
    (hpar : IsParallelogramAtOrigin K) (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K := by
  sorry

-- junk, self-refuting: `1 / q` at `q = 0` in `hq` leaves `1 / p = 1`, which `hp : 1 < p` refutes.
#well_defined_obligations volume_lpSum_eq_of_isParallelogramAtOrigin
prove_well_defined volume_lpSum_eq_of_isParallelogramAtOrigin by
  all_goals try first
    | (obtain ⟨a, b, -, rfl⟩ := hpar
       have hc := (Set.toFinite ({0, a, b, a + b} : Set ℝ²)).isCompact_convexHull (𝕜 := ℝ)
       have h0 : (0 : ℝ²) ∈ convexHull ℝ ({0, a, b, a + b} : Set ℝ²) :=
         subset_convexHull ℝ _ (by simp)
       exact lpSum_wellDefinedAt (by linarith) hc.isBounded hc.neg.isBounded h0 (by simpa using h0))
    | exact (rsConstant_wellDefinedAt hp hq).1
    | exact (rsConstant_wellDefinedAt hp hq).2

/--
**Conjecture 5 (Fradelizi-Manui-Meyer-Ndiaye, 2026).** Among planar convex bodies with a
centre of symmetry containing the origin, for $p > 1$, equality in Corollary 29 holds only for
parallelograms with a vertex at the origin.
-/
@[category research open, AMS 52]
theorem isParallelogramAtOrigin_of_volume_lpSum_eq :
    answer(sorry) ↔ ∀ (K : Set ℝ²), Convex ℝ K → IsCompact K → (interior K).Nonempty →
      HasCentreOfSymmetry K → (0 : ℝ²) ∈ K → ∀ p q : ℝ, 1 < p → 1 / p + 1 / q = 1 →
        volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K →
          IsParallelogramAtOrigin K := by
  sorry

-- junk, self-refuting: `1 / q` at `q = 0` in `hq` leaves `1 / p = 1`, which `hp : 1 < p` refutes.
#well_defined_obligations isParallelogramAtOrigin_of_volume_lpSum_eq
prove_well_defined isParallelogramAtOrigin_of_volume_lpSum_eq by
  all_goals try first
    | exact lpSum_wellDefinedAt (by linarith) ‹IsCompact _›.isBounded ‹IsCompact _›.neg.isBounded
        ‹(0 : ℝ²) ∈ _› (by simpa using ‹(0 : ℝ²) ∈ _›)
    | exact (rsConstant_wellDefinedAt ‹(1 : ℝ) < _› ‹1 / (_ : ℝ) + 1 / _ = 1›).1
    | exact (rsConstant_wellDefinedAt ‹(1 : ℝ) < _› ‹1 / (_ : ℝ) + 1 / _ = 1›).2

/-- At $p = 2$ the conjugate is also $2$, and $\Gamma(3/2)^2 / \Gamma(2) = \pi/4$, so the
constant is $\pi/2 + 2$. -/
@[category API, AMS 52]
theorem rsConstant_two : rsConstant 2 = π / 2 + 2 := by
  have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have h2 : (1 : ℝ) + 2 / 2 = 2 := by norm_num
  rw [rsConstant, h1, h2, Real.Gamma_two]
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  nlinarith [this, Real.pi_pos]

end Arxiv.«2607.03582»
