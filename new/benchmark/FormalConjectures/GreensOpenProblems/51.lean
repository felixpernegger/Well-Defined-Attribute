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

-- port: ported from `old/benchmark/FormalConjectures/GreensOpenProblems/51.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

-- ported: Mathlib v4.35.0-rc2 does not synthesize `Module (ZMod 2) (𝔽₂ n)` over the
-- semiring of `ZMod 2` as a field (`DivisionRing`, `FiniteDimensional`) without this.
set_option backward.isDefEq.respectTransparency false


/-!
# Green's Open Problem 51

*References:*
- [Gr24] [Green's Open Problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.51)
- [Gr13] B. J. Green, Restriction and Kakeya phenomena, notes from a 2003 course.
  Available at http://people.maths.ox.ac.uk/greenbj/papers/rkp.pdf
- [Sa11] Sanders, Tom. "Green's sumset problem at density one half."
  Acta Arithmetica 146.1 (2011): 91-101.
- [Gr02] Green, Ben. "Arithmetic progressions in sumsets."
  Geometric & Functional Analysis GAFA 12.3 (2002): 584-597.
- [Ruz91] Ruzsa, Imre Z. "Arithmetic progressions in sumsets."
  Acta Arithmetica 60.2 (1991): 191-202.
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/51.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open Filter Real
open scoped Pointwise

namespace Green51

/-- The largest dimension of a coset guaranteed to be contained in $2A$ for $A \subseteq \mathbb{F}_2^n$ with density $\alpha$. -/
@[well_defined if [α ≤ (1 : ℝ)]
  by all_goals try wd_conds]
noncomputable def guaranteedMaxCosetDim (n : ℕ) (α : ℝ) : ℕ :=
  sInf { maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) | (A : Finset (𝔽₂ n)) (_h : A.dens ≥ α) }

-- Some `A` has density `≥ α` iff `α ≤ 1` (`univ`); otherwise the `sInf` is the junk `sInf ∅ = 0`.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (n : ℕ) (α : ℝ) : guaranteedMaxCosetDim n α if α ≤ 1 := by
-- |   intro n α
-- |   wd_unfold
-- |   constructor
-- |   · rintro ⟨-, ⟨_, A, hA, -⟩, -⟩
-- |     exact le_trans hA (by exact_mod_cast A.dens_le_one)
-- |   · intro h
-- |     exact ⟨fun _ _ => inferInstance, ⟨_, Finset.univ, by simpa using h, rfl⟩, OrderBot.bddBelow _⟩

/--
Suppose that $A \subset \mathbb{F}_2^n$ is a set of density $\alpha$. What is the largest size of coset
guaranteed to be contained in $2A$?

We phrase this by asking for the exact function $F(\alpha, n)$ giving the maximum dimension
of a guaranteed coset.
-/
@[category research open, AMS 5 11]
theorem green_51 : answer(sorry) = guaranteedMaxCosetDim := by
  sorry

-- junk, benign: for `α > 1` no `A` has density `≥ α`, and `guaranteedMaxCosetDim n α` is the junk
-- `sInf ∅ = 0`; densities above `1` are degenerate, and the answer is left open (`sorry`).
#well_defined_obligations green_51
attribute [well_defined] green_51

/-- It is known that $A + A$ must contain a coset of dimension $\gg_\alpha n$ [Gr13]. -/
@[category research solved, AMS 5 11]
theorem green_51.lower :
    ∀ (α : ℝ), 0 < α → α ≤ 1 →
    ∃ c > 0, ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ guaranteedMaxCosetDim n α := by
  sorry

#well_defined_obligations green_51.lower
attribute [well_defined] green_51.lower

/-- It is known that $A + A$ need not contain a coset of dimension $n - \sqrt{n}$ [Gr13]. -/
@[category research solved, AMS 5 11]
theorem green_51.upper :
    ∃ α > 0, α ≤ 1 ∧ ∀ᶠ (n : ℕ) in atTop, (guaranteedMaxCosetDim n α : ℝ) < (n : ℝ) - sqrt n := by
  sorry

#well_defined_obligations green_51.upper
attribute [well_defined] green_51.upper

/--
Suppose that $A \subset \mathbb{F}_2^n$ has density $\alpha > 1/2 - C/\sqrt{n}$.
Does $A + A$ contain a subspace of co-dimension $O_C(1)$? [Sa11, Question 5.1]
-/
@[category research open, AMS 5 11]
theorem green_51.one_half :
    answer(sorry) ↔ ∀ (k : ℝ), 0 < k →
      ∃ (c : ℕ), ∀ᶠ (n : ℕ) in atTop,
        ∀ (α : ℝ), α > (1/2 : ℝ) - k / sqrt (n : ℝ) → α ≤ 1 →
          n ≤ guaranteedMaxCosetDim n α + c := by
  sorry

-- junk, benign: `k / √n` divides by `√0 = 0` at `n = 0`, invisible to `∀ᶠ n in atTop`;
-- `guaranteedMaxCosetDim n α` is well defined since `α ≤ 1`.
#well_defined_obligations green_51.one_half
attribute [well_defined] green_51.one_half

/--
The largest length of an arithmetic progression guaranteed to be contained in $A+A$
for $A \subseteq \{1, \dots, N\}$ with density $\alpha$.
-/
@[well_defined if [∀ (x : ℕ), ∀ A ⊆ Finset.Icc (1 : ℕ) N, α * (↑N : ℝ) ≤ (↑A.card : ℝ) → Set.Nonempty (α := ℕ) {l : ℕ | ∃ s ⊆ (↑A : Set ℕ) + (↑A : Set ℕ), s.IsAPOfLength (↑l : ℕ∞)},
    ∀ (x : ℕ), ∀ A ⊆ Finset.Icc (1 : ℕ) N, α * (↑N : ℝ) ≤ (↑A.card : ℝ) → BddAbove (α := ℕ) {l : ℕ | ∃ s ⊆ (↑A : Set ℕ) + (↑A : Set ℕ), s.IsAPOfLength (↑l : ℕ∞)},
    Set.Nonempty (α := ℕ) {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc (1 : ℕ) N) (_ : α * (↑N : ℝ) ≤ (↑A.card : ℝ)), sSup {l : ℕ | ∃ s ⊆ (↑A : Set ℕ) + (↑A : Set ℕ), s.IsAPOfLength (↑l : ℕ∞)} = x},
    BddBelow (α := ℕ) {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc (1 : ℕ) N) (_ : α * (↑N : ℝ) ≤ (↑A.card : ℝ)), sSup {l : ℕ | ∃ s ⊆ (↑A : Set ℕ) + (↑A : Set ℕ), s.IsAPOfLength (↑l : ℕ∞)} = x}]
  by all_goals try wd_conds]
noncomputable def guaranteedMaxAPLength (N : ℕ) (α : ℝ) : ℕ :=
  sInf { sSup {l : ℕ | ∃ s ⊆ (A + A : Set ℕ), s.IsAPOfLength (l : ℕ∞)}
       | (A : Finset ℕ) (_hA : A ⊆ Finset.Icc 1 N) (_h : α * (N : ℝ) ≤ A.card) }

/-- It is known that $A + A$ must contain an arithmetic progression of length $\sim \exp(c (\log N)^{1/2})$ [Gr02]. -/
@[category research solved, AMS 5 11]
theorem green_51.lower_ap :
    ∀ (α : ℝ), 0 < α → α ≤ 1 →
      ∃ c > 0, ∀ᶠ (N : ℕ) in atTop,
        exp (c * log (N : ℝ) ^ (1/2 : ℝ)) ≤ guaranteedMaxAPLength N α := by
  sorry

-- junk, benign: `log N` at `N = 0` (`0 < N` fails), invisible to `∀ᶠ N in atTop`. The other
-- obligations hold: `guaranteedMaxAPLength N α` is well defined for `α ≤ 1` (`Icc 1 N` has
-- `α N ≤ N` elements; the APs in the finite `A + A` include `∅` and have length `≤ #(A + A)`), and
-- `0 ≤ log N`.
#well_defined_obligations green_51.lower_ap
attribute [well_defined] green_51.lower_ap

/--
It is known that $A + A$ need not contain an arithmetic progression of length
$\sim \exp(c (\log N)^{2/3 + \varepsilon})$, for any $\varepsilon > 0$ [Ruz91].
-/
@[category research solved, AMS 5 11]
theorem green_51.upper_ap :
    ∀ (α : ℝ), 0 < α → α < 1/2 → ∀ (ε : ℝ), 0 < ε →
      ∃ c > 0, ∀ᶠ (N : ℕ) in atTop,
        guaranteedMaxAPLength N α ≤ exp (c * log (N : ℝ) ^ (2/3 + ε : ℝ)) := by
  sorry

-- junk, benign: `log N` at `N = 0` (`0 < N` fails), invisible to `∀ᶠ N in atTop`. The other
-- obligations hold: `guaranteedMaxAPLength N α` is well defined for `α < 1 / 2` (`Icc 1 N` has
-- `α N ≤ N` elements; the APs in the finite `A + A` include `∅` and have length `≤ #(A + A)`), and
-- `0 ≤ log N`.
#well_defined_obligations green_51.upper_ap
attribute [well_defined] green_51.upper_ap

end Green51
