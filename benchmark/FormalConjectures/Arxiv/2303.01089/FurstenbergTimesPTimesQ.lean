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

-- port: ported from `Archive/benchmark/FormalConjectures/Arxiv/2303.01089/FurstenbergTimesPTimesQ.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Furstenberg's `times p, times q` conjectures

*Reference:* [arxiv/2303.01089](https://arxiv.org/abs/2303.01089)
**Around Furstenberg's times $p$, times $q$ conjecture: times $p$-invariant measures
with some large Fourier coefficients**
by *Catalin Badea, Sophie Grivaux*
-/

/-! Mirrored from `FormalConjectures/Arxiv/2303.01089/FurstenbergTimesPTimesQ.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Arxiv/RESULTS.md` for the triage. -/

noncomputable section

open scoped Topology
open Filter MeasureTheory UnitAddCircle

namespace Arxiv.id2303_01089

notation "𝕋" => UnitAddCircle

/--
Two integers $p, q \ge 2$ are multiplicatively independent if
$\log p / \log q$ is irrational.
-/
-- `log p` needs `p > 0`, and `log q` needs `q > 0` and is `≠ 0` iff moreover `q ≠ 1`.
@[well_defined if [(0 : ℕ) < p,
    (1 : ℕ) < q]
  by all_goals try first
    | wd_conds
    | exact_mod_cast h_wd_1
    | exact_mod_cast (by omega : 0 < q)
    | (rw [Real.log_ne_zero]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega)]
def MultiplicativelyIndependent (p q : ℕ) : Prop := Irrational (Real.log p / Real.log q)

/--
The map $T_n$ sends $x$ to $nx \bmod 1$ on the additive circle.
-/
@[well_defined]
def Tn (n : ℕ) (x : 𝕋) := n • x

@[category API, AMS 28]
lemma Tn_continuous (n : ℕ) : Continuous (Tn n) := continuous_nsmul n

/--
A set $F$ is $T_n$-invariant if $T_n(F) \subseteq F$.
-/
@[well_defined]
def IsTnInvariant (n : ℕ) (F : Set 𝕋) : Prop := Tn n '' F ⊆ F

/--
A set $A$ is an atom if it has positive measure and for all $B \subseteq A$ measurable,
either $\mu(B) = 0$ or $\mu(B) = \mu(A)$.
-/
@[well_defined]
def MeasureTheory.IsAtom {α : Type*} {m0 : MeasurableSpace α} (μ : Measure α) (A : Set α) : Prop :=
  0 < μ A ∧ ∀ B ⊆ A, MeasurableSet B → μ B = 0 ∨ μ B = μ A

/--
A measure is atomless if it has no atoms.
-/
class MeasureTheory.IsAtomLess {α : Type*} {m0 : MeasurableSpace α} (μ : Measure α) : Prop where
  NoAtoms : ∀ A, MeasurableSet A → ¬ MeasureTheory.IsAtom μ A

@[well_defined]
def UnitAddCircle.ProbabilityMeasure : ProbabilityMeasure 𝕋 :=
  ⟨volume, IsProbabilityMeasure.mk UnitAddCircle.measure_univ⟩

/--
**Conjecture 1.3** (the $\times p, \times q$ conjecture): the only atomless Borel probability
measure on $\mathbb{T}$ which is both $T_p$- and $T_q$-invariant is the Lebesgue measure.
-/
@[category research open, AMS 37]
theorem conjecture_1_3 {p q : ℕ} (hp : 2 <= p) (hq : 2 <= q) (hpq : MultiplicativelyIndependent p q)
    {μ : Measure 𝕋} [IsProbabilityMeasure μ] [MeasureTheory.IsAtomLess μ]
    (hmup : MeasurePreserving (Tn p) μ μ)
    (hmuq : MeasurePreserving (Tn q) μ μ) :
    μ = volume := by
  sorry

#well_defined_obligations conjecture_1_3
attribute [well_defined] conjecture_1_3

/--
**Conjecture 1.4**: if $\mu$ is an atomless $T_p$-invariant Borel probability measure on
$\mathbb{T}$, then $T_{q^n}\mu$ converges weak-star to Lebesgue measure.
This paper disproves the conjecture.
-/
@[category research solved, AMS 37]
theorem conjecture_1_4 :
    answer(False) ↔
      ∀ p q : ℕ, 2 <= p → 2 <= q → MultiplicativelyIndependent p q →
        ∀ μ : ProbabilityMeasure 𝕋,
          MeasureTheory.IsAtomLess μ.1 → MeasurePreserving (Tn p) μ μ →
          Tendsto (fun n : ℕ => μ.map (Tn (q ^ n))) atTop
            (𝓝 UnitAddCircle.ProbabilityMeasure) := by
  sorry

#well_defined_obligations conjecture_1_4
attribute [well_defined by
  all_goals exact Filter.Eventually.of_forall fun _ => (Tn_continuous _).measurable.aemeasurable
  ] conjecture_1_4

end Arxiv.id2303_01089
