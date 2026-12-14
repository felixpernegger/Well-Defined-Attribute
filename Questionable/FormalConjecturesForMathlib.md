# Questionable tags: `FormalConjecturesForMathlib`

See `README.md` for the rule and the entry format.

- `SimpleGraph.largestInducedTreeSize` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean)):
  tagged `Finite α, Nonempty α`. Without vertices there is no induced tree (a tree is nonempty),
  so `0` is the `sSup ∅` junk, not the size of a largest tree. Drop `Nonempty α` to read `0` as
  the size of the largest induced tree of the empty graph.
- `SimpleGraph.averageEccentricity` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Eccentricity.lean)):
  tagged `G.Connected`. The docstring documents `0` for the graph without vertices, where there is
  no average; disconnected graphs (`toNat ⊤ = 0`) are undocumented junk. Weaken the tag to
  `G.Preconnected` to accept the empty-graph convention.
- `SimpleGraph.distMin` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean)):
  tagged `S.Nontrivial, ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v`. The docstring documents `0` for fewer
  than two vertices, where there is no minimum. Drop `S.Nontrivial` to accept the convention
  (`computableDistMin` is tagged the same way, without its own entry).
- `SimpleGraph.eccSet` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean)):
  tagged `S.Nonempty, G.Connected`. The docstring documents `0` for empty `S`, though every vertex
  is at distance `⊤` from `∅`. Drop `S.Nonempty` to accept the convention.
- `SimpleGraph.distAvgSet` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean)):
  tagged `S.Nontrivial, ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v`. The docstring documents `0` for fewer
  than two vertices, where there is no average. Drop `S.Nontrivial` to accept the convention.
- `SimpleGraph.isInducedC4` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean)):
  tagged pairwise distinctness of `a b c d`. It is a `Bool` predicate, but for repeated vertices it
  answers `true` on a single edge (`isInducedC4 G a b a b`); the docstring presupposes distinct
  vertices. `countInducedC4` guards it. Drop the tag to treat it as a predicate (total).
- `SimpleGraph.computable_dist` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean)):
  tagged `G.Reachable u v`, as `SimpleGraph.dist`, which it equals. The docstring documents `0` for
  unreachable `v` without calling it junk.
- `SimpleGraph.minEvenDistance` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean)):
  tagged `G.evenDistancePairs.Nonempty`. The docstring documents `0` if there is no positive even
  distance, where there is no minimum. (`maxEvenDistance` is total: `0` is the `⊥` of no values.)
- `SimpleGraph.averageEvenDistance` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean)):
  tagged `G.evenDistancePairs.Nonempty`. The docstring documents `0` if there is no positive even
  distance, where there is no average.
- `NormalNumber.digitSeq` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/NumberTheory/NormalNumber.lean)):
  tagged `2 ≤ b, 0 ≤ x`. The docstring documents the digits of `Int.fract x`, which for negative `x` are not the digits of
  `x` after the radix point (normality is unaffected, as digits are complemented). Drop `0 ≤ x` to
  accept the floor convention; `2 ≤ b` is undocumented junk (as `Nat.digits`).
- `SimpleGraph.circumference` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean)):
  tagged `G.cycleLengths.Nonempty, BddAbove G.cycleLengths`. The docstring documents `0` for
  acyclic graphs; this is Diestel's convention and the supremum `⊥` of no lengths (as
  `SimpleGraph.maxDegree`), but there is no longest cycle (`girth` is tagged `¬ G.IsAcyclic`).
  Drop `G.cycleLengths.Nonempty` to accept the convention; the boundedness part is the plain
  `sSup` junk for infinite graphs.
- `SimpleGraph.secondSmallestDegree` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean)):
  tagged `1 < Fintype.card α`. The docstring documents `0` for graphs with at most one vertex
  "conventionally"; such graphs have no second-smallest degree. Drop the tag to accept the
  convention.
- `SimpleGraph.Ls` ([mirror](../WellDefinedMathlib/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/SpanningTree.lean)):
  tagged `G.Connected`. The docstring documents `0` for disconnected graphs, which have no
  spanning tree (it is `sSup ∅` in `ℝ`). Drop the tag to accept the documented value.
