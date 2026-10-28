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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/4.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 4

*Reference:* [Ben Green's Open Problem 4](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.4 Problem 4)
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/4.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

namespace Green4

/-- A set in a monoid is product-free if there are no elements `x, y, z` in the set such that
`x * y = z`. -/
@[well_defined]
def ProdFree {M : Type*} [Monoid M] (S : Set M) : Prop := ∀ x ∈ S, ∀ y ∈ S, x * y ∉ S

/-- What is the largest product-free set in the alternating group $A_n$? -/
@[category research open, AMS 20]
theorem green_4 (n : ℕ) :
    let S : ∀ n, Set (alternatingGroup <| Fin n) := answer(sorry)
    MaximalFor (ProdFree (M := alternatingGroup <| Fin n)) Set.ncard (S n) := by
  sorry

#well_defined_obligations green_4
attribute [well_defined by
  all_goals wd_lt_tactics
  ] green_4

/-- Defines a family of subsets of $A_n$ where each permutation $\pi$ in a subset obeys $\pi(x)$
and $\forall v \in I$, $\pi(v)\notin I$ for a fixed $x$ and $I$. It is easy to demonstrate that such
a subset is product-free, because for any a,b,c in such a set, $(a*b) (x)=a(b(x))\notin I$ but $c(x)
in I$
-/
@[well_defined]
def extremalFamily {n : ℕ} (x : Fin n) (I : Set (Fin n)) : Set <| alternatingGroup <| Fin n :=
  {π | π.val x ∈ I ∧ Disjoint (I.image π) I}

/-- In the case of large n, the problem was solved in
[On the largest product-free subsets of the alternating groups](https://arxiv.org/pdf/2205.15191).
Specifically, this theorem formalizes the statement of theorem 1.1 in the mentioned paper
-/
@[category research solved, AMS 20]
theorem large_green_4 : ∀ᶠ n in .atTop,
    ∀ S, MaximalFor (ProdFree (M := alternatingGroup <| Fin n)) Set.ncard S →
    ∃ x I, S = extremalFamily x I ∨ S = (extremalFamily x I).image (·⁻¹) := by
  sorry

#well_defined_obligations large_green_4
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals wd_lt_tactics
  ] large_green_4

end Green4
