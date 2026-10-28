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

-- port: ported from `Archive/benchmark/FormalConjectures/WrittenOnTheWallII/GraphConjecture142.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Written on the Wall II - Conjecture 142

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

/-! Mirrored from `FormalConjectures/WrittenOnTheWallII/GraphConjecture142.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/WrittenOnTheWallII/RESULTS.md` for the triage. -/

namespace WrittenOnTheWallII.GraphConjecture142

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 142](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):

For a simple connected graph $G$,
$\mathrm{tree}(G) \ge (2/3) \cdot \mathrm{girth}(G) + \mathrm{ecc}(B)$
where $\mathrm{tree}(G)$ is the largest induced tree size, $\mathrm{girth}(G)$
is the length of the shortest cycle ($0$ if acyclic), $B$ is the set of
boundary vertices (those of maximum eccentricity), and $\mathrm{ecc}(B)$ is
the eccentricity of the set $B$.

**Proof sketch.** The proof first strengthens the real-valued target to the
integral bound
$$
\mathrm{ecc}(B) + \mathrm{girth}(G)
  - \lfloor \mathrm{girth}(G) / 3 \rfloor \leq \mathrm{tree}(G).
$$
For a cyclic graph, start with a shortest cycle $K$. It is chordless, so
removing one vertex leaves an induced path on $\mathrm{girth}(G)-1$ vertices.
Shortest paths from selected vertices to $K$ are called *descents*. Pairwise
noninteracting descents attach to the retained cycle path as disjoint branches.
If two descents interact, the proof cuts at the first interaction encountered
from the outer endpoint toward the cycle and splices the paths there.
Minimality of that interaction makes the retained prefix disjoint and
nonadjacent to the first descent; geodesicity excludes chords, while girth at
least five rules out extra cross-edges and cycle attachments.

Choose a vertex realizing $\mathrm{ecc}(B)$ and two endpoints of a diametral
geodesic. Either two of their descents interact, directly giving a sufficiently
long spliced tree, or all three are separate, in which case a three-point
distance inequality forces their total length to be large enough. This proves
the integral bound in the main range. Girths three and four, small
$\mathrm{ecc}(B)$, and the two remaining congruence cases are handled by
separate geodesic/cycle certificates with one or two descents; the acyclic case
follows from a diametral path. Finally,
$$
\mathrm{girth}(G)-\lfloor\mathrm{girth}(G)/3\rfloor
  = \lceil 2\,\mathrm{girth}(G)/3\rceil
  \geq 2\,\mathrm{girth}(G)/3,
$$
which gives the stated real-valued inequality.

The argument was developed with assistance from ChatGPT Pro. The linked Lean 4
formalization was produced with assistance from OpenAI Codex and checked by
Lean.
-/
@[category research solved, AMS 5,
  formal_proof using formal_conjectures at "https://github.com/AlperTheKing/formal-conjectures/blob/46bf39015f5c3c3ba3bfcf9f752b4b1e49b584ac/FormalConjecturesForMathlib/WrittenOnTheWallII/GraphConjecture142Proof.lean#L3927-L3932"]
theorem conjecture142 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let B : Set α := (maxEccentricityVertices G : Set α)
    (2 : ℝ) / 3 * (G.girth : ℝ) + (eccSet G B : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  sorry

-- junk, benign: `G.girth` is the junk `0` for acyclic `G` (trees), as the docstring states ("0 if
-- acyclic"); the solved bound covers that case (diametral path). The other obligations (some
-- vertex of maximum eccentricity, `Finite α`) hold.
#well_defined_obligations conjecture142
attribute [well_defined] conjecture142

-- Sanity checks

/-- The `largestInducedTreeSize` is nonneg. -/
@[category test, AMS 5]
example (G : SimpleGraph (Fin 3)) : 0 ≤ largestInducedTreeSize G := Nat.zero_le _

/-- `eccSet G` returns a natural number (nonneg). -/
@[category test, AMS 5]
example (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :
    0 ≤ eccSet G (maxEccentricityVertices G) :=
  Nat.zero_le _

end WrittenOnTheWallII.GraphConjecture142
