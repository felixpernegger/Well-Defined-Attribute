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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/498.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 498

*References:*
- [erdosproblems.com/498](https://www.erdosproblems.com/498)
- [Er61] Erdős, Paul, *Some unsolved problems*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221-254.
- [Er45] Erdős, P., _On a lemma of Littlewood and Offord_. Bull. Amer. Math. Soc. (1945), 898-902.
- [Kl65] Kleitman, Daniel J., _On a lemma of Littlewood and Offord on the distribution of certain
  sums_. Math. Z. (1965), 251-259.
- [Kl70] Kleitman, Daniel J., _On a lemma of Littlewood and Offord on the distributions of linear
  combinations of vectors_. Advances in Math. (1970), 155-157.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/498.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos498

/--
Let $z_1,\ldots,z_n\in\mathbb{C}$ with $1\leq \lvert z_i\rvert$ for $1\leq i\leq n$. Let $D$ be an
arbitrary disc of radius $1$. Is it true that the number of sums of the shape
$$\sum_{i=1}^n\epsilon_iz_i \textrm{ for }\epsilon_i\in \{-1,1\}$$
which lie in $D$ is at most $\binom{n}{\lfloor n/2\rfloor}$?

A strong form of the Littlewood-Offord problem. Erdős [Er45] proved this is true if
$z_i\in\mathbb{R}$, and for general $z_i\in\mathbb{C}$ proved a weaker upper bound of
$$\ll \frac{2^n}{\sqrt{n}}.$$
This was solved in the affirmative by Kleitman [Kl65], who also later generalised this to
arbitrary Hilbert spaces [Kl70].

See also [395].
-/
@[category research solved, AMS 5, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos498.lean#L2006"]
theorem erdos_498 : answer(True) ↔
    ∀ (n : ℕ) (z : Fin n → ℂ), (∀ i, 1 ≤ ‖z i‖) → ∀ c : ℂ,
      {ε : Fin n → ℤ | (∀ i, ε i = -1 ∨ ε i = 1) ∧
        (∑ i, (ε i : ℂ) * z i) ∈ Metric.ball c 1}.ncard ≤ n.choose (n / 2) := by
  sorry

-- intended truncation: `n.choose (n / 2)` is the central binomial coefficient `C(n, ⌊n / 2⌋)`.
#well_defined_obligations erdos_498
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try
    exact (Set.Finite.pi (t := fun _ => ({-1, 1} : Set ℤ)) fun _ => Set.toFinite _).subset
      fun ε hε i _ => by simpa using hε.1 i
  ] erdos_498

end Erdos498
