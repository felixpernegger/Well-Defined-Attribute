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

-- port: ported from `Archive/benchmark/FormalConjectures/Paper/ReedOmegaDeltaChi.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Reed's omega, delta, and chi conjecture

*References*:
- [B. Reed,  ω Δ and χ, J. Graph Theory 27 (1998) 177-212.](https://onlinelibrary.wiley.com/doi/10.1002/(SICI)1097-0118(199804)27:4%3C177::AID-JGT1%3E3.0.CO;2-K)
- [openproblemgarden](http://www.openproblemgarden.org/op/reeds_omega_delta_and_chi_conjecture)
- [mathoverflow/37923](https://mathoverflow.net/questions/37923) asked by user [Andrew D. King](https://mathoverflow.net/users/4580/andrew-d-king)
-/

/-! Mirrored from `FormalConjectures/Paper/ReedOmegaDeltaChi.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Paper/RESULTS.md` for the triage. -/

open scoped Finset

namespace ReedOmegaDeltaChi

/--
For a graph $G$, we define $\Delta(G)$ to be the maximum degree, $\omega(G)$ to be the size of the
largest clique subgraph, and $\chi(G)$ to be the chromatic number. Reed's omega, delta, and chi
conjecture states that $$\chi(G) \leq \lceil \frac{1}{2}(\omega(G) + \Delta(G) + 1) \rceil.$$
-/
@[category research open, AMS 5]
theorem reed_omega_delta_chi_conjecture :
  ∀ {V : Type} (G : SimpleGraph V),
    let χ := G.chromaticNumber
    let ω := G.ecliqueNum
    let Δ := G.emaxDegree
    2 * χ ≤ ω + Δ + 2 := by
  sorry

#well_defined_obligations reed_omega_delta_chi_conjecture
attribute [well_defined] reed_omega_delta_chi_conjecture

/--
For a finite graph $G$, we define $\Delta(G)$ to be the maximum degree, $\omega(G)$ to be the
size of the largest clique subgraph, and $\chi(G)$ to be the chromatic number. Reed's omega,
delta, and chi conjecture states that $$\chi(G) \leq \lceil \frac{1}{2}(\omega(G) + \Delta(G) + 1) \rceil.$$
-/
@[category research open, AMS 5]
theorem reed_omega_delta_chi_conjecture_for_finite_graphs :
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let χ := G.chromaticNumber
    let ω := G.cliqueNum
    let Δ := G.maxDegree
    2 * χ ≤ ω + Δ + 2 := by
  sorry

#well_defined_obligations reed_omega_delta_chi_conjecture_for_finite_graphs
attribute [well_defined by
  all_goals wd_erdos
  ] reed_omega_delta_chi_conjecture_for_finite_graphs

/--
The simplest open case is when $\Delta(G) = 6$ and $\omega(G) = 2$.
-/
@[category research open, AMS 5]
theorem reed_conjecture_Δ_6_ω_2 :
  ∀ {V : Type} (G : SimpleGraph V), G.emaxDegree = 6 ∧ G.cliqueNum = 2 → G.chromaticNumber ≤ 5 := by
    sorry

#well_defined_obligations reed_conjecture_Δ_6_ω_2
attribute [well_defined by
  -- A clique of size `n` gives a vertex of degree `n - 1 ≤ Δ = 6`.
  classical
  refine ⟨7, ?_⟩
  rintro n ⟨s, hs⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [← hs.card_eq]; simp
  have h1 : ((s.erase v : Finset V) : Set V).encard ≤ G.edegree v := by
    apply Set.encard_le_encard
    intro w hw
    rw [Finset.mem_coe, Finset.mem_erase] at hw
    exact hs.isClique hv hw.2 (Ne.symm hw.1)
  have h2 : G.edegree v ≤ 6 := ‹G.emaxDegree = 6› ▸ le_iSup (fun v => G.edegree v) v
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem hv, hs.card_eq] at h1
  have := h1.trans h2
  norm_cast at this
  omega
  ] reed_conjecture_Δ_6_ω_2

end ReedOmegaDeltaChi
