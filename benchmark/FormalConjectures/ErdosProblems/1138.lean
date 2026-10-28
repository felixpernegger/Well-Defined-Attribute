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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1138.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1138

*References:*
- [erdosproblems.com/1138](https://www.erdosproblems.com/1138)
- [Va99] Vardi, I., Prime census. (1999).
- [Kum26] Kumrawat, S., [Disproof of Erdős Problem 1138](https://sourish-kumrawat.github.io/papers/Erdos_1138.pdf).

Note that the conjecture has a claimed disproof found at:
https://sourish-kumrawat.github.io/papers/Erdos_1138.pdf,
see the discussion section on the Erdos problems website for more information.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1138.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Filter Asymptotics Real Set

namespace Erdos1138

/--
The maximal prime gap below $x$, i.e. $d(x) = \max_{p_n < x}(p_{n+1} - p_n)$, where $p_n$
denotes the $n$-th prime.
-/
@[well_defined]
noncomputable def sup_primeGap (x : ℝ) : ℕ := (Finset.range (primeCounting' ⌈x⌉₊)).sup primeGap

/--
The filter on $\mathbb{R} \times \mathbb{R}$ corresponding to sending $x \to \infty$ subject to $x/2 < y < x$
-/
@[well_defined]
abbrev snd_gt_half_fst : Filter (ℝ × ℝ) := atTop.comap Prod.fst ⊓ 𝓟 {p | p.2 ∈ Ioo (p.1 / 2) p.1}

/-- Given a pair $(x,y)$, this is the amount of primes in the interval above $y$, of length
equalling the largest prime gap before $x$, scaled by a constant $C$.
-/
@[well_defined _ x1 if [∀ (x y : ℝ), x1 = (x, y) → (0 : ℝ) ≤ y + C * (↑(Erdos1138.sup_primeGap x) : ℝ),
    ∀ (x y : ℝ), x1 = (x, y) → (0 : ℝ) ≤ y]
  by all_goals try wd_conds]
noncomputable def primeCount_Ioc_mul_const (C : ℝ) : (ℝ × ℝ) → ℝ :=
  fun (x, y) ↦ (primeCounting ⌊y + C * sup_primeGap x⌋₊ - primeCounting ⌊y⌋₊)

/--
**Erdős Problem 1138.**
Let $x/2 < y < x$ and $C > 1$. If $d = \max_{p_n < x}(p_{n+1} - p_n)$,
where $p_n$ denotes the $n$-th prime, then is it true that
$$\pi(y + Cd) - \pi(y) \sim \frac{Cd}{\log y}$$?
-/
@[category research solved, AMS 11,
formal_proof using formal_conjectures at "https://github.com/YanYablonovskiy/formal-conjectures/blob/7c134317104d3b98ecc751afbb79ec0adddf8e7c/FormalConjectures/ErdosProblems/1138a.lean#L496"]
theorem erdos_1138 : answer(False) ↔ ∀C > 1,
    primeCount_Ioc_mul_const C ~[snd_gt_half_fst] fun (x, y) ↦
      C * (sup_primeGap x) / Real.log y := by
  sorry

#well_defined_obligations erdos_1138
attribute [well_defined by all_goals try wd_eventually] erdos_1138

end Erdos1138
