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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/SquarePacking.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Packing

This file contains a number of open problems related to the minimal size of a square (or circle)
that can contain a given number of unit squares (or circles).
In each case, we provide a known upper bound, and ask for the least such size.

*References:*
- [Wikipedia on packing of squares](https://en.wikipedia.org/wiki/Square_packing)
- [Wikipedia on packing of circles in a circle](https://en.wikipedia.org/wiki/Circle_packing_in_a_circle)
- [Wikipedia on packing of circles in a square](https://en.wikipedia.org/wiki/Circle_packing_in_a_square)
- Friedman, Erich (2009), "Packing unit squares in squares: a survey and new results",
  Electronic Journal of Combinatorics, 1000, Dynamic Survey 7
- Pirl, U. (1969),
  ["Der Mindestabstand von $n$ in der Einheitskreisscheibe gelegenen Punkten"](https://doi.org/10.1002/mana.19690400110),
  Mathematische Nachrichten, 40: 111–124
- A website with visualizations of packings:
  [link](https://erich-friedman.github.io/packing/)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/SquarePacking.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open EuclideanGeometry

open scoped NNReal

universe u

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
@[well_defined if [∀ (p : ℝ^(2 : ℕ)), (0 : (fun (x : Fin (2 : ℕ)) ↦ ℝ) (0 : Fin (2 : ℕ))) < p.ofLp (0 : Fin (2 : ℕ)) → p.ofLp (0 : Fin (2 : ℕ)) < side → nat_lit 1 < (2 : ℕ),
    ∀ (p : ℝ^(2 : ℕ)), (0 : (fun (x : Fin (2 : ℕ)) ↦ ℝ) (0 : Fin (2 : ℕ))) < p.ofLp (0 : Fin (2 : ℕ)) → p.ofLp (0 : Fin (2 : ℕ)) < side → (0 : (fun (x : Fin (2 : ℕ)) ↦ ℝ) (1 : Fin (2 : ℕ))) < p.ofLp (1 : Fin (2 : ℕ)) → nat_lit 1 < (2 : ℕ)]
  by all_goals try wd_conds]
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/--
The unit square as a subset of the Euclidean plane.
-/
@[well_defined]
def UnitSquare : Set ℝ² := Square 1

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
@[well_defined]
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/--
The unit circle as a subset of the Euclidean plane.
-/
@[well_defined]
def UnitCircle : Set ℝ² := Circle 1

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

/--
The degenerate circle is empty.
-/
@[category test, AMS 51]
theorem circle_zero : Circle 0 = ∅ := by
  ext p
  simp only [Circle, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
    NNReal.coe_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  positivity

/--
Eleven unit squares can be packed into a square of side length < 3.877084.

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category textbook, AMS 51]
theorem eleven_square_packing_in_square_bound :
    Nonempty (Packing 11 UnitSquare (Square 3.877084)) := by
  sorry

#well_defined_obligations eleven_square_packing_in_square_bound
attribute [well_defined] eleven_square_packing_in_square_bound

/--
What is the smallest square that can contain 11 unit squares?

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category research open, AMS 51]
theorem least_eleven_square_packing_in_square :
    IsLeast {x : ℝ | Nonempty (Packing 11 UnitSquare (Square x))} answer(sorry) := by
  sorry

#well_defined_obligations least_eleven_square_packing_in_square
attribute [well_defined] least_eleven_square_packing_in_square

/--
Seventeen unit squares can be packed into a square of side length < 4.6756.

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category textbook, AMS 51]
theorem seventeen_square_packing_in_square_bound :
    Nonempty (Packing 17 UnitSquare (Square 4.6756)) := by
  sorry

#well_defined_obligations seventeen_square_packing_in_square_bound
attribute [well_defined] seventeen_square_packing_in_square_bound

/--
What is the smallest square that can contain 17 unit squares?

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category research open, AMS 51]
theorem least_seventeen_square_packing_in_square :
    IsLeast {x : ℝ | Nonempty (Packing 17 UnitSquare (Square x))} answer(sorry) := by
  sorry

#well_defined_obligations least_seventeen_square_packing_in_square
attribute [well_defined] least_seventeen_square_packing_in_square

/--
Three unit squares can be packed into a circle of radius $(5 \sqrt{17}) / 16 \approx 1.288$.

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_circle)
-/
@[category textbook, AMS 51]
theorem three_square_packing_in_circle_bound :
    Nonempty (Packing 3 UnitSquare (Circle ((5 * NNReal.sqrt 17) / 16))) := by
  sorry

#well_defined_obligations three_square_packing_in_circle_bound
attribute [well_defined] three_square_packing_in_circle_bound

/--
What is the smallest circle that can contain 3 unit squares?

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_circle)
-/
@[category research open, AMS 51]
theorem least_three_square_packing_in_circle :
    IsLeast {r : ℝ≥0 | Nonempty (Packing 3 UnitSquare (Circle r))} answer(sorry) := by
  sorry

#well_defined_obligations least_three_square_packing_in_circle
attribute [well_defined] least_three_square_packing_in_circle

/--
Twenty-one unit circles can be packed into a square of side length < 9.359.

Reference: [Visualizations](https://erich-friedman.github.io/packing/cirinsqu/)
-/
@[category textbook, AMS 51]
theorem twenty_one_circle_packing_in_square_bound :
    Nonempty (Packing 21 UnitCircle (Square 9.359)) := by
  sorry

#well_defined_obligations twenty_one_circle_packing_in_square_bound
attribute [well_defined] twenty_one_circle_packing_in_square_bound

/--
What is the smallest square that can contain 21 unit circles?
-/
@[category research open, AMS 51]
theorem least_twenty_one_circle_packing_in_square :
    IsLeast {x : ℝ | Nonempty (Packing 21 UnitCircle (Square x))} answer(sorry) := by
  sorry

#well_defined_obligations least_twenty_one_circle_packing_in_square
attribute [well_defined] least_twenty_one_circle_packing_in_square

/--
Fifteen unit circles can be packed into a circle of radius
$1 + \sqrt{6 + 2/\sqrt{5} + 4 \sqrt{1 + 2/\sqrt{5}}} \approx 4.521$.

Reference:
Graham RL, Lubachevsky BD, Nurmela KJ, Ostergard PRJ.
Dense packings of congruent circles in a circle. Discrete Math 1998;181:139–154.
-/
@[category textbook, AMS 51]
theorem fifteen_circle_packing_in_circle_bound :
    Nonempty (Packing 15 UnitCircle
      (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +
        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))))) := by
  sorry

#well_defined_obligations fifteen_circle_packing_in_circle_bound
attribute [well_defined by
  all_goals wd_arith
  ] fifteen_circle_packing_in_circle_bound

/--
What is the smallest circle that can contain 15 unit circles?

Reference:
Graham RL, Lubachevsky BD, Nurmela KJ, Ostergard PRJ.
Dense packings of congruent circles in a circle. Discrete Math 1998;181:139–154.
[Pirl (1969)](https://doi.org/10.1002/mana.19690400110) conjectured this configuration to be optimal.
-/
@[category research open, AMS 51]
theorem least_fifteen_circle_packing_in_circle :
    IsLeast {r : ℝ≥0 | Nonempty (Packing 15 UnitCircle (Circle r))} answer(sorry) := by
  sorry

#well_defined_obligations least_fifteen_circle_packing_in_circle
attribute [well_defined] least_fifteen_circle_packing_in_circle

end SquarePacking
