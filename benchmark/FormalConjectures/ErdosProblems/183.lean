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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/183.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 183

*References:*
- [erdosproblems.com/183](https://www.erdosproblems.com/183)
- [Er61] Erdős, P., *Graph theory and probability. II*. Canad. J. Math. (1961), 346-352.
- [OpenAI26] OpenAI, *Ten advances in mathematics and theoretical computer science*. (2026).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/183.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter

open scoped Topology

namespace Erdos183

/-- `n` forces a monochromatic triangle on `k` colours when every `k`-colouring of the edges
of `K_n` has a colour class containing a triangle. -/
@[well_defined]
def ForcesMonochromaticTriangle (n k : ℕ) : Prop :=
  ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), ¬ C.CliqueFree 3

/-- $R(3;k)$, the minimal `n` such that every `k`-colouring of the edges of `K_n` contains a
monochromatic triangle. -/
@[well_defined if [Set.Nonempty (α := ℕ) {n : ℕ | Erdos183.ForcesMonochromaticTriangle n k},
    BddBelow (α := ℕ) {n : ℕ | Erdos183.ForcesMonochromaticTriangle n k}]
  by all_goals try wd_conds]
noncomputable def multicolourTriangleRamsey (k : ℕ) : ℕ :=
  sInf {n : ℕ | ForcesMonochromaticTriangle n k}

/--
Let $R(3;k)$ be the minimal $n$ such that if the edges of $K_n$ are coloured with $k$ colours
then there must exist a monochromatic triangle. Determine
$$\lim_{k\to \infty}R(3;k)^{1/k}.$$

There is no finite limit: $R(3;k)^{1/k}\to\infty$. This was established by OpenAI [OpenAI26]
along with the explicit superexponential lower bound in
`erdos_183.variants.explicit_lower_bound`.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean"]
theorem erdos_183 :
    Tendsto (fun k : ℕ => (multicolourTriangleRamsey k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop atTop := by
  sorry

#well_defined_obligations erdos_183
attribute [well_defined by all_goals try wd_eventually] erdos_183

/--
The explicit bound behind `erdos_183`: for every $k\geq 2$,
$$R(3;k)\geq \left(\frac{k^{1/3}}{6e^{38}\log k}\right)^k.$$
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean"]
theorem erdos_183.variants.explicit_lower_bound :
    ∀ k : ℕ, 2 ≤ k →
      (((1 : ℝ) / (6 * Real.exp 38)) * (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ)) ^ k ≤
        (multicolourTriangleRamsey k : ℝ) := by
  sorry

#well_defined_obligations erdos_183.variants.explicit_lower_bound
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  · exact (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  -- sorry: Ramsey's theorem for `k` colours: some `n` forces a monochromatic triangle.
  · sorry
  ] erdos_183.variants.explicit_lower_bound

end Erdos183
