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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/505.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 505

*Reference:* [erdosproblems.com/505](https://www.erdosproblems.com/505)

**Borsuk's conjecture** (1933): Is every bounded set of diameter 1 in $\mathbb{R}^n$
the union of at most $n + 1$ sets of diameter strictly less than 1?

Erdős [Er44] suspected this is false for sufficiently large $n$. Confirmed
by Kahn–Kalai [KK93], who disproved the conjecture for $n \geq 2015$.
The current best is $n \geq 63$ (Grinsztajn, 2026); the smallest refereed
counterexample is $n = 64$ (Jenrich–Brouwer, 2014).

The conjecture is true for $n \leq 3$ (Eggleston [Eg55] for $n = 3$).

### References

- [Bo33] Borsuk, K. (1933). *Drei Sätze über die n-dimensionale euklidische Sphäre*.
  Fund. Math. 20, 177–190.
- [Er44] Erdős, P. (1944). Remarks on a conjecture of Borsuk.
- [Eg55] Eggleston, H. G. (1955). *Covering a three-dimensional set with sets of
  smaller diameter*. J. London Math. Soc. 30, 11–24.
- [KK93] Kahn, J., Kalai, G. (1993). *A counterexample to Borsuk's conjecture*.
  Bull. Amer. Math. Soc. 29, 60–62.

This file points to the canonical formalization in
`FormalConjectures.Wikipedia.BorsukConjecture`.

### AI disclosure

Lean 4 code in this file was drafted with assistance from Claude (Anthropic).
The mathematical content and references are the author's own work.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/505.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/Wikipedia/BorsukConjecture.lean`, which the upstream file imports.

open Metric Bornology

open scoped EuclideanGeometry

namespace Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

/--
`HasBorsukCover k s` means that the set `s` can be covered by `k` sets, each of strictly
smaller extended diameter than `s`.

We use the extended diameter `Metric.ediam` rather than `Metric.diam`: the latter takes the
junk value `0` on unbounded sets, which would make `Set.univ` a covering set of "small"
diameter. With `Metric.ediam`, a set of diameter `0` has no Borsuk cover, and an unbounded
set has no finite Borsuk cover, matching Borsuk's formulation for bounded sets with at
least two points.
-/
@[well_defined]
def HasBorsukCover (k : ℕ) (s : Set E) : Prop :=
  ∃ c : Fin k → Set E, s ⊆ ⋃ i, c i ∧ ∀ i, ediam (c i) < ediam s

/--
**Borsuk's conjecture** in dimension `n`: every bounded subset of $\mathbb{R}^n$ with at
least two points can be partitioned into $n + 1$ sets of strictly smaller diameter.
-/
@[well_defined]
def BorsukConjecture (n : ℕ) : Prop :=
  ∀ s : Set (ℝ^n), IsBounded s → s.Nontrivial → HasBorsukCover (n + 1) s

/--
**Borsuk's conjecture**, open range: every bounded subset of $\mathbb{R}^n$ with at least two
points can be partitioned into $n + 1$ sets of strictly smaller diameter, for
$4 \leq n \leq 62$.

The conjecture is known to be true for $n \leq 3$ and false for $n \geq 63$.
-/
@[category research open, AMS 52]
theorem borsuk_conjecture (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 62) : BorsukConjecture n := by
  sorry

/-- **Borsuk's conjecture** in dimension $4$, the smallest open case. -/
@[category research open, AMS 52]
theorem borsuk_conjecture.four : BorsukConjecture 4 := by
  sorry

/--
**Partial result in dimension $4$**: every bounded subset of $\mathbb{R}^4$ with at least two
points can be partitioned into $9$ sets of strictly smaller diameter. Proved by Lassak [La82],
who showed more generally that $2^{n-1} + 1$ parts suffice in $\mathbb{R}^n$.
-/
@[category research solved, AMS 52]
theorem borsuk_conjecture.four.nine_parts (s : Set (ℝ^4)) (hs : IsBounded s)
    (hs' : s.Nontrivial) : HasBorsukCover 9 s := by
  sorry

/--
**Partial result in dimension $4$**: every bounded subset of $\mathbb{R}^4$ with at least two
points can be partitioned into $8$ sets of strictly smaller diameter. Claimed by Tolmachev and
Voronov [TV26] via computer-assisted partitions of a truncated Lassak cover, with floating-point
verification; the preprint is not yet refereed.
-/
@[category research solved, AMS 52]
theorem borsuk_conjecture.four.eight_parts (s : Set (ℝ^4)) (hs : IsBounded s)
    (hs' : s.Nontrivial) : HasBorsukCover 8 s := by
  sorry

/-- **Borsuk's conjecture** holds vacuously in dimension $0$: the space is a single point. -/
@[category test, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L118"]
theorem borsuk_conjecture.zero : BorsukConjecture 0 := by
  sorry

/--
**Borsuk's conjecture** in dimension $1$: a bounded set of reals with at least two points
splits at the midpoint of its smallest enclosing interval into two parts of smaller diameter.
-/
@[category textbook, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L126"]
theorem borsuk_conjecture.one : BorsukConjecture 1 := by
  sorry

/-- **Borsuk's conjecture** in the plane, proved by Borsuk [Bo33]. -/
@[category research solved, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L131"]
theorem borsuk_conjecture.two : BorsukConjecture 2 := by
  sorry

/-- **Borsuk's conjecture** in dimension $3$, proved by Perkal [Pe47] and Eggleston [Eg55]. -/
@[category research solved, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L136"]
theorem borsuk_conjecture.three : BorsukConjecture 3 := by
  sorry

/--
**Borsuk's conjecture** is false in general: Kahn and Kalai [KK93] gave counterexamples in
dimension $1325$ and in every dimension $n > 2014$.
-/
@[category research solved, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L144"]
theorem borsuk_conjecture.not_forall : ¬ ∀ n, BorsukConjecture n := by
  sorry

/-- **Borsuk's conjecture** fails in dimension $65$, by Bondarenko [Bo14]. -/
@[category research solved, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L149"]
theorem borsuk_conjecture.not_sixty_five : ¬ BorsukConjecture 65 := by
  sorry

/--
**Borsuk's conjecture** fails in dimension $64$, by Jenrich and Brouwer [JB14]. This is the
smallest dimension with a refereed counterexample.
-/
@[category research solved, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L157"]
theorem borsuk_conjecture.not_sixty_four : ¬ BorsukConjecture 64 := by
  sorry

/--
**Borsuk's conjecture** fails in dimension $63$, by a 321-point configuration found in 2026
by Grinsztajn [Gr26] and independently by Konz and Ji [Ji26]. This is the smallest dimension
in which the conjecture is currently known to be false.
-/
@[category research solved, AMS 52,
  formal_proof using formal_conjectures at
    "https://github.com/mo271/formal-conjectures/blob/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/BorsukConjecture.lean#L166"]
theorem borsuk_conjecture.not_sixty_three : ¬ BorsukConjecture 63 := by
  sorry

end Borsuk

open Metric Set Borsuk

namespace Erdos505

/-- **Erdős Problem 505** (disproved). Borsuk's conjecture is false for
sufficiently large $n$: there exists a dimension $n$ and a bounded set
$S \subseteq \mathbb{R}^n$ with at least two points that cannot be
covered by $n + 1$ subsets each of strictly smaller diameter.

Erdős [Er44] suspected this. Disproved by Kahn–Kalai [KK93] for
$n \geq 2015$. Currently known to be false for $n \geq 63$.
A formal proof was formalised by Boris Alexeev using Aristotle. -/
@[category research solved, AMS 52,
  formal_proof using lean4 at
    "https://github.com/plby/lean-proofs/blob/96cd54930d844e3655e6bb89b96b65516397dae9/src/v4.24.0/ErdosProblems/Erdos505.lean#L1153"]
theorem erdos_505 : type_of% borsuk_conjecture.not_forall := by
  sorry

#well_defined_obligations erdos_505
attribute [well_defined] erdos_505

/-- **Borsuk's conjecture, small dimensions**: `Borsuk.BorsukConjecture n` holds for
$n \leq 3$. Elementary for $n \leq 1$, proved by Borsuk [Bo33] for $n = 2$ and by
Eggleston [Eg55] for $n = 3$. -/
@[category research solved, AMS 52]
theorem erdos_505.small_dim (n : ℕ) (hn : n ≤ 3) : BorsukConjecture n := by
  sorry

#well_defined_obligations erdos_505.small_dim
attribute [well_defined] erdos_505.small_dim

end Erdos505
