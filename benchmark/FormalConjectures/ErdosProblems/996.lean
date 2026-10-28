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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/996.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 996

*Reference:*
 - [erdosproblems.com/996](https://www.erdosproblems.com/996)
 - [Er49d] Erdös, P. "On the strong law of large numbers." Transactions of the American Mathematical
    Society 67.1 (1949): 51-56.
 - [Ma66] Matsuyama, Noboru. "On the strong law of large numbers." Tohoku Mathematical Journal,
    Second Series 18.3 (1966): 259-269.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/996.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real

namespace Erdos996

@[well_defined _ _ x4 if [∀ (x : ℤ), Membership.mem (γ := Finset ℤ) (Icc (-(↑k : ℤ)) (↑k : ℤ)) x → CompleteSpace ℂ ∧ Integrable (↑(↑f : AddCircle T →ₘ[haarAddCircle] ℂ) : AddCircle T → ℂ) haarAddCircle]
  by all_goals try wd_conds]
noncomputable def fourierPartial {T : ℝ} [hT : Fact (0 < T)] (f : Lp ℂ 2 (@haarAddCircle T hT))
    (k : ℕ) : AddCircle T → ℂ :=
  fun x => ∑ i ∈ Icc (-k : ℤ) k, fourierCoeff f i • fourier i x

/-- Does there exists a positive constant `C` such that for all `f ∈ L²[0,1]` and all lacunary
sequences `n`, if `‖f - fₖ‖₂ = O(1 / log log log k ^ C)`, then for almost every `x`,
`lim ∑ k ∈ Finset.range N, f (n k • x)) / N = ∫ t, f t ∂t`? -/
@[category research open, AMS 42]
theorem erdos_996 : answer(sorry) ↔
    ∃ (C : ℝ), 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
    (fun k => 1 / (log (log (log k))) ^ C)
    →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
    (𝓝 (∫ t, f t ∂haarAddCircle)) := by
  sorry

-- junk, benign: `log (log (log k))` is junk for small `k` inside `=O[atTop]`, and `/ N` at `N = 0`
-- inside `Tendsto … atTop`. Measurability, `eLpNorm … ≠ ⊤` and integrability hold (`f ∈ L²` on a
-- probability space, `fourierPartial f k` is a trigonometric polynomial).
#well_defined_obligations erdos_996
attribute [well_defined by all_goals try wd_eventually] erdos_996

/-- The following theorem is proved in [Ma66]. -/
@[category research solved, AMS 42]
theorem erdos_996.variants.log2 : ∀ (C : ℝ), 0.5 < C →
    ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
    (fun k => 1 / (log (log k)) ^ C)
    →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
    (𝓝 (∫ t, f t ∂haarAddCircle)) := by
  sorry

-- junk, benign: `log (log k)` is junk for small `k` inside `=O[atTop]`, and `/ N` at `N = 0` inside
-- `Tendsto … atTop`. Measurability, `eLpNorm … ≠ ⊤` and integrability hold (`f ∈ L²` on a
-- probability space, `fourierPartial f k` is a trigonometric polynomial).
#well_defined_obligations erdos_996.variants.log2
attribute [well_defined by all_goals try wd_eventually] erdos_996.variants.log2

end Erdos996
