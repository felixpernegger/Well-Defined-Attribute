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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/119.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 119

*References:*
- [erdosproblems.com/119](https://www.erdosproblems.com/119)
- [Be91] Beck, J., The modulus of polynomials with zeros on the unit circle: A problem of Erdős.
  Annals of Math. (1991), 609-651.
- [Er57] Erdős, Paul, Some unsolved problems. Michigan Math. J. (1957), 291-300.
- [Er61] Erdős, Paul, Some unsolved problems. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221-254.
- [Er64b] Erdős, P., Problems and results on diophantine approximations. Compositio Math. (1964),
  52-65.
- [Er82e] Erdős, Paul, Some of my favourite problems which recently have been solved. (1982), 59--79.
- [Er90] Erdős, Paul, Some of my favourite unsolved problems. A tribute to Paul Erdős (1990),
  467-478.
- [Er97f] Erdős, Paul, Some unsolved problems. Combinatorics, geometry and probability (Cambridge,
  1993) (1997), 1-10.
- [Ha74] Hayman, W. K., Research problems in function theory: new problems. (1974), 155--180.
- [Li77] Linden, C. N., The modulus of polynomials with zeros on the unit circle. Bull. London Math.
  Soc. (1977), 65--69.
- [Va99] Various, Some of Paul's favorite problems. Booklet produced for the conference "Paul Erdős
  and his mathematics", Budapest, July 1999 (1999).
- [Wa80] Wagner, Gerold, On a problem of Erdős in {D}iophantine approximation. Bull. London Math.
  Soc. (1980), 81--88.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/119.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Finset Set

namespace Erdos119

/-
Here we use 0-indexing for generality and convenience, while in the original problem
formulation 1-indexing was used. This change does not affect the meaning of the problem.
In the description of the problem below we remain faithful to the original one.
-/

/-- Let $z_i$ be an infinite sequence of complex numbers such that $|z_i| = 1$ for all $i \geq 1$.
For $n \geq 1$ let $p_n(z) = \prod_{i \leq n} (z - z_i)$. -/
@[well_defined _ _ x2]
noncomputable def p (z : ℕ → ℂ) (n : ℕ) : ℂ → ℂ :=
    fun w => ∏ i ∈ range n, (w - z i)

/-- Let $M_n = \max_{|z| = 1} |p_n(z)|$. -/
-- port: the dumped conditions (`0 ≤ normSq`, `Nonempty` at `w = 1`, `BddAbove` by
-- `∏ (1 + ‖z i‖)`) hold for every `z` and `n`; they are proved instead (the bound is the proof of
-- old's `erdos_119.parts.ii`).
@[well_defined by
  all_goals first
    | exact Complex.normSq_nonneg _
    | exact ⟨_, 1, by simp, rfl⟩
    | (refine ⟨∏ i ∈ Finset.range n, (1 + ‖z i‖), ?_⟩
       rintro _ ⟨w, hw, rfl⟩
       calc ‖p z n w‖ ≤ ∏ i ∈ Finset.range n, ‖w - z i‖ := Finset.norm_prod_le _ _
         _ ≤ ∏ i ∈ Finset.range n, (1 + ‖z i‖) :=
             Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
               (fun i _ => (norm_sub_le _ _).trans (by rw [hw])))]
noncomputable def M (z : ℕ → ℂ) (n : ℕ) : ℝ :=
    sSup { (‖p z n w‖) | (w : ℂ) (_ : ‖w‖ = 1) }

/--
Is it true that $\limsup M_n = \infty$?

This is Problem 4.1 in [Ha74] where it is attributed to Erdős.

The weaker conjecture that $\limsup M_n=\infty$ was proved by Wagner [Wa80], who show that there is
some $c>0$ with $M_n>(\log n)^c$ infinitely often.
-/
@[category research solved, AMS 30, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos119.lean#L1759"]
theorem erdos_119.parts.i :
    answer(True) ↔ ∀ (z : ℕ → ℂ) (hz : ∀ i : ℕ, ‖z i‖ = 1),
      atTop.limsup (fun n => (M z n : EReal)) = ⊤ := by
  sorry

#well_defined_obligations erdos_119.parts.i
attribute [well_defined by all_goals wd_lt_tactics] erdos_119.parts.i

/--
Is it true that there exists $c > 0$ such that for infinitely many $n$ we have $M_n > n^c$?

The second question was answered by Beck [Be91], who proved that there exists some $c>0$ such that
$\max_{n\leq N} M_n > N^c$.
-/
@[category research solved, AMS 30, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos119.lean#L1712"]
theorem erdos_119.parts.ii :
    answer(True) ↔ ∀ (z : ℕ → ℂ) (hz : ∀ i : ℕ, ‖z i‖ = 1),
      ∃ (c : ℝ) (hc : c > 0), Infinite {n : ℕ | M z n > n ^ c} := by
  sorry

#well_defined_obligations erdos_119.parts.ii
-- port: `Nonempty` and `BddAbove` are proved at the definition of `M` now.
attribute [well_defined by all_goals wd_lt_tactics] erdos_119.parts.ii

/--
Is it true that there exists $c > 0$ such that, for all large $n$, $\sum_{k \leq n} M_k > n^{1 + c}$?

The \$100 prize was offered for the third question in [Er97f]. This was resolved by GPT 5.6 and
Korsky (see the proof claims), who proved that $\sum_{k\leq n}M_k \gg \frac{n^{5/4}}{\sqrt{\log n}}$
(and hence for infinitely many $n$ we have $M_n> n^{1/4-o(1)}$).
-/
@[category research solved, AMS 30, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos119.lean#L1687"]
theorem erdos_119.parts.iii :
    answer(True) ↔ ∀ (z : ℕ → ℂ) (hz : ∀ i : ℕ, ‖z i‖ = 1),
      ∃ (c : ℝ) (hc : c > 0), ∀ᶠ n in atTop,
        ∑ k ∈ range n, M z k > n ^ (1 + c) := by
  sorry

#well_defined_obligations erdos_119.parts.iii
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals wd_lt_tactics
  ] erdos_119.parts.iii

end Erdos119
