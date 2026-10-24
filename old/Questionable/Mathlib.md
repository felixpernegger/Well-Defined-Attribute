# Questionable tags: Mathlib

See `README.md` for the rule and the entry format. These entries were collected from the comments
of the mirror when this folder was created.

## Documented values tagged as junk

- `List.headI` ([mirror](../WellDefinedMathlib/Mathlib/Data/List/Defs.lean)): tagged
  `l ≠ []`. The docstring documents `[].headI = default`.
- `Set.ncard` ([mirror](../WellDefinedMathlib/Mathlib/Data/Set/Card.lean)): tagged `s.Finite`.
  The docstring documents `s.ncard = 0` for infinite `s`.
- `Nat.card` ([mirror](../WellDefinedMathlib/Mathlib/SetTheory/Cardinal/Finite.lean)): tagged
  `Finite α`. The docstring documents `Nat.card α = 0` for infinite `α`.
- `Matroid.restrict` ([mirror](../WellDefinedMathlib/Mathlib/Combinatorics/Matroid/Minor/Restrict.lean)):
  tagged `R ⊆ M.E`. The docstring documents the value for `R ⊄ M.E` instead of calling it junk.
  It is tagged because the honest restriction only makes sense for `R ⊆ M.E`.
- `analyticOrderNatAt` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Analytic/Order.lean)):
  the locally zero case is also tagged. The docstring presents `0` for it as part of the
  definition, but the order of vanishing of the zero function is `∞`.
- `Nat.digits` ([mirror](../WellDefinedMathlib/Mathlib/Data/Nat/Digits/Defs.lean)): tagged
  `2 ≤ b`. The docstring documents `digits 1 n = List.replicate n 1` and `digits 0 n = [n]`,
  which are not expansions in a base. Drop the tag to accept the documented conventions.
- `Nat.floor` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/Order/Floor/Defs.lean)): tagged
  `0 ≤ a`. The docstring documents `⌊a⌋₊ = 0` for negative `a`, and statements use `⌊x⌋₊` as a
  clamped floor on purpose. Drop the tag to accept the clamping.
- `SimpleGraph.minDegree` ([mirror](../WellDefinedMathlib/Mathlib/Combinatorics/SimpleGraph/Finite.lean)):
  tagged `Nonempty V`. The docstring documents `0` for the graph without vertices, where there is
  no minimum. (`maxDegree` is `-- total`: `0` is the supremum of no degrees in `ℕ`.)
- `Polynomial.natDegree` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/Polynomial/Degree/Defs.lean)):
  tagged `p ≠ 0`. The docstring documents `natDegree 0 = 0`, but the zero polynomial has degree
  `⊥`. Statements often bound `natDegree p` where `p ≠ 0` is obvious; drop the tag if the
  obligations are too noisy.
- `Nat.findGreatest` ([mirror](../WellDefinedMathlib/Mathlib/Data/Nat/Find.lean)): tagged
  `∃ i ≤ n, P i`. The docstring documents `0` if there is no such `i`, though `P 0` need not hold.
- `SimpleGraph.diam` ([mirror](../WellDefinedMathlib/Mathlib/Combinatorics/SimpleGraph/Diam.lean)):
  tagged `G.ediam ≠ ⊤`. The docstring documents `0` for unbounded or disconnected graphs.
- `Module.finrank` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/Dimension/Finrank.lean)):
  tagged `Module.rank R M < ℵ₀`. The docstring documents `0` for infinite rank as a convention.
- `ENNReal.toReal`, `ENNReal.toNNReal` ([mirror](../WellDefinedMathlib/Mathlib/Basic/ENNReal/Basic.lean)):
  tagged `x ≠ ⊤`. The docstrings document `∞ ↦ 0`.
- `ENNReal.ofReal` ([mirror](../WellDefinedMathlib/Mathlib/Basic/ENNReal/Basic.lean)): tagged
  `0 ≤ x`. The docstring documents the clamp to `0`, which measure theory uses on purpose
  (`ofReal (b - a)` is the length of an empty interval). Drop the tag, together with the one of
  `Nat.floor`, if clamps should count as defined.
- `EReal.toReal` ([mirror](../WellDefinedMathlib/Mathlib/Data/EReal/Basic.lean)): tagged
  `x ≠ ⊤, x ≠ ⊥`. The docstring documents `±∞ ↦ 0`.
- `EReal.toENNReal` ([mirror](../WellDefinedMathlib/Mathlib/Data/EReal/Basic.lean)): tagged
  `0 ≤ x`. The docstring documents the clamp to `0`.
- `EReal.mul` ([mirror](../WellDefinedMathlib/Mathlib/Data/EReal/Basic.lean)): tagged against
  `0 * ±∞`. The docstring documents `0 * x = 0` (the convention of measure theory), but it is an
  indeterminate form.
- `ArithmeticFunction.pow` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean)):
  tagged `k ≠ 0 ∨ n ≠ 0`. The docstring documents `pow 0 0 = 0`, though `0 ^ 0 = 1`.
- `ENat.toNat` ([mirror](../WellDefinedMathlib/Mathlib/Data/ENat/Basic.lean)): tagged `x ≠ ⊤`.
  The docstring documents `⊤ ↦ 0`.
- `Nat.factorizationLCMLeft`, `Nat.factorizationLCMRight` ([mirror](../WellDefinedMathlib/Mathlib/Data/Nat/Factorization/Defs.lean)):
  tagged `a ≠ 0, b ≠ 0`. The docstrings document `1` if `a` or `b` is `0`.

## Extra hypotheses (stronger than the documented junk)

- `Matrix.parabolicEigenvalue` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean)):
  adds `(2 : K) ≠ 0`. In characteristic 2, `trace / 2 = 0` is not the eigenvalue.
- `ProbabilityTheory.covarianceBilinDual` ([mirror](../WellDefinedMathlib/Mathlib/Probability/Moments/CovarianceBilinDual.lean)):
  adds `IsFiniteMeasure μ` and `CompleteSpace E`, the hypotheses of `covarianceBilinDual_apply`.
  Without them, the centering `∫ x, x ∂μ` can be the Bochner junk `0`. Drop them if too
  restrictive.
- `CauchyFilter.extend` ([mirror](../WellDefinedMathlib/Mathlib/Topology/UniformSpace/Completion.lean)):
  adds `CompleteSpace β`, because without it the `limUnder` is junk at Cauchy filters whose image
  does not converge. `T0Space β` is left out as an almost always present axiom.
- `Real.circleAverage` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Integral/CircleAverage.lean)):
  keeps `CompleteSpace E`. The definition does not need it, but the docstring names it as the
  junk case.

## Missing hypotheses (weaker than the true domain)

- `derivWithin` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/Deriv/Basic.lean)):
  no `UniqueDiffWithinAt 𝕜 s x`, because the docstring only documents the non-differentiable
  junk. Without it the derivative within `s` is not unique.
- `VectorField.lieBracketWithin` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/VectorField.lean)):
  no `UniqueDiffWithinAt 𝕜 s x`, as for `derivWithin`.
- `VectorField.mlieBracketWithin` ([mirror](../WellDefinedMathlib/Mathlib/Geometry/Manifold/VectorField/LieBracket.lean)):
  no `UniqueMDiffWithinAt I s x`.
- `NormedSpace.exp` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Normed/Algebra/Exponential.lean)):
  only the documented junk. The `tsum` is also junk when the series does not converge, which
  never happens in Banach algebras, so summability is not required.

## Guessed or quantified conditions

- `Matrix.ToLieAlgebra` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/Lie/SerreConstruction.lean)):
  the value is a type. `Matrix.IsFiniteCartan` (needs an extra `[Fintype B]`) is a guess for
  "Cartan matrix", and it excludes generalized (Kac–Moody) Cartan matrices.
- `SimplexCategoryGenRel.simplicialEvalσ` ([mirror](../WellDefinedMathlib/Mathlib/AlgebraicTopology/SimplexCategory/GeneratorsRelations/NormalForms.lean)):
  "admissible" and "out of bounds" refer to an `m` that is not an argument, so `m` is
  quantified. Admissibility is monotone in `m`, so this amounts to `L` being strictly increasing.

## Design questions

- `Nat.Pseudoperfect`, `Nat.Abundant`, `Nat.Weird` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/FactorisationProperties.lean)):
  should predicates get conditions at all? `Nat.Abundant 0` is false, not junk. See
  `old/AUDIT.md` §4.
- `NumberField.absMulHeight₁` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/Height/NumberField.lean)):
  the docstring says the junk value is `0`, but the code returns `1`, so `absLogHeight₁` gets `0`.
