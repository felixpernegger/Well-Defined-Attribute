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
- `SimpleGraph.Subgraph.degree` ([mirror](../WellDefinedMathlib/Mathlib/Combinatorics/SimpleGraph/Subgraph.lean)):
  tagged `v ∈ G'.verts`. The docstring documents `0` for vertices outside the subgraph, which
  have no degree in it. Drop the tag to read `degree` as the number of neighbours in `G'`.
- `SimpleGraph.Subgraph.induce` ([mirror](../WellDefinedMathlib/Mathlib/Combinatorics/SimpleGraph/Subgraph.lean)):
  tagged `s ⊆ G'.verts`. The docstring documents the value for `s ⊄ G'.verts` (vertex set `s`,
  edges of `G'`) instead of calling it junk; tagged as `Matroid.restrict`, because only then is
  `G'.induce s ≤ G'` an induced subgraph of `G'`. Drop the tag to accept the documented value.
- `Real.toNNReal` ([mirror](../WellDefinedMathlib/Mathlib/Basic/NNReal/Defs.lean)): tagged
  `0 ≤ r`. The docstring documents the clamp to `0`, as for `ENNReal.ofReal`. Drop the tag,
  together with those of `Nat.floor` and `ENNReal.ofReal`, if clamps should count as defined.
- `orderOf`, `addOrderOf` ([mirror](../WellDefinedMathlib/Mathlib/GroupTheory/OrderOfElement.lean)):
  tagged `IsOfFinOrder x` (`IsOfFinAddOrder x`). The docstrings document `0` for infinite order
  "by convention". `0` is also the generator of `{n | x ^ n = 1}` (`orderOf_dvd_iff_pow_eq_one`
  holds unconditionally), as `ringChar`; drop the tags to accept that reading.
- `MeasureTheory.Measure.Subtype.measureSpace` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Measure/Restrict.lean)):
  tagged `NullMeasurableSet {x | p x} volume`. Undocumented: `volume.comap Subtype.val` is the
  `comap` junk `0` otherwise. Questionable because the head is a (local) instance definition, so
  obligations arise wherever it is inferred; drop the tag if instance-valued definitions should not
  be tagged.
- `SimpleGraph.extremalNumber` ([mirror](../WellDefinedMathlib/Mathlib/Combinatorics/SimpleGraph/Extremal/Basic.lean)):
  tagged `H.Free (⊥ : SimpleGraph (Fin n))`. The docstring documents `0` if `H` is contained in
  every graph on `n` vertices, where there is no `H`-free graph to maximize over. Drop the tag to
  read it as the supremum `⊥` of no edge counts (as `SimpleGraph.maxDegree`).
- `Matrix.specialUnitaryGroup` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/UnitaryGroup.lean)):
  tagged `IsUnit (2 : α)`, following the docstring ("only correct if 2 is invertible"). For the
  orthogonal group this is right, but `det = 1` is the usual `SU` in every characteristic; drop
  the tag if the caveat was only meant for `specialOrthogonalGroup`.
- `fderivWithin` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/FDeriv/Defs.lean)):
  no `UniqueDiffWithinAt 𝕜 s x`, as for `derivWithin`. The docstring also documents the choice of
  `0` when it is one of several derivatives, so the derivative within `s` need not be unique.
- `MeasureTheory.eLpNorm` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean)):
  tagged `AEStronglyMeasurable f μ`. The docstring documents `∞` for functions that are not a.e.
  strongly measurable. The documented `eLpNorm f 0 μ = 0` is kept as the `L⁰` convention (it makes
  `MemLp f 0 μ` mean a.e. strong measurability); add `p ≠ 0` to count it as junk.
- `GradedObject.finrankSupport` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/Homology/EulerCharacteristic.lean)):
  tagged `∀ i, Module.rank R (X i) < ℵ₀`. The value is a set, but the docstring says "indices
  where the rank is nonzero", and indices of infinite rank are left out (junk `finrank = 0`).
  Drop the tag to treat it as the support of `finrank`; `eulerChar` already assumes finite ranks.
- `LieModule.lowerCentralSeriesLast` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/Lie/Nilpotent.lean)):
  tagged `LieModule.IsNilpotent L M`. The docstring documents `⊥` for non-nilpotent modules, which
  have no last non-trivial term (as for `nilpotencyLength`).
- `CartanMatrix.dₙ` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/Lie/SerreConstruction.lean)):
  tagged `4 ≤ n`, as the docstring requires. `D 2` and `D 3` still give `so(4)` and `so(6)`, and
  only `D 1 = A 1` gives `sl₂` instead of `so(2)`; the honest condition would be `n ≠ 1`.
- `SimplexCategoryGenRel.standardσ` ([mirror](../WellDefinedMathlib/Mathlib/AlgebraicTopology/SimplexCategory/GeneratorsRelations/NormalForms.lean)):
  tagged `IsAdmissible m₂ L`. The docstring says it is "intended to behave well only when the list
  is admissible". Only out-of-range entries are junk (`Fin.ofNat` wraps them); unsorted in-range
  lists still give an honest composite, so admissibility is stronger than needed.
- `Real.rpow` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean)):
  tagged `0 ≤ x, x = 0 → 0 ≤ y`, as the existing tag of `x ^ y`. The docstring documents
  `0 ^ y = 0` for `y < 0` and calls negative bases "somewhat arbitrary".
- `Matroid.restrictIndepMatroid` ([mirror](../WellDefinedMathlib/Mathlib/Combinatorics/Matroid/Minor/Restrict.lean)):
  tagged `R ⊆ M.E`, as `Matroid.restrict`, which is built from it. The docstring describes the value
  for any `R`, but the honest restriction only makes sense for `R ⊆ M.E`.
- `List.getI` ([mirror](../WellDefinedMathlib/Mathlib/Data/List/Defs.lean)): tagged
  `n < l.length`. The docstring documents `default` out of bounds (as `headI`).
- `List.getLastI` ([mirror](../WellDefinedMathlib/Mathlib/Data/List/Defs.lean)): tagged
  `l ≠ []`. The docstring documents `default` for `[]` (as `headI`).
- `List.takeI` ([mirror](../WellDefinedMathlib/Mathlib/Data/List/Defs.lean)): tagged
  `n ≤ l.length`. The docstring documents padding with `default`. Padding may be the point of
  `takeI`; drop the tag to accept it.
- `ZMod.val` ([mirror](../WellDefinedMathlib/Mathlib/Data/ZMod/Basic.lean)): tagged `n ≠ 0`.
  The docstring documents `Int.natAbs` on `ZMod 0 = ℤ`, which does not represent negative
  classes. Most uses carry `[NeZero n]`; drop the tag if `natAbs` counts as an honest value.
- `ArithmeticFunction.eulerProduct` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/ArithmeticFunction/LFunction.lean)):
  tagged with the hypothesis of `tendsTo_eulerProduct_of_tendsTo` (`f i n` is eventually
  `(1 : ArithmeticFunction R) n` along `cofinite`, for every `n`). The value is a `tprod`, junk `1`
  when not multipliable; the condition is sufficient but not necessary. Replace it by
  multipliability if the (local) topology can be named.
- `Nat.Deficient` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/FactorisationProperties.lean)):
  tagged `n ≠ 0` as `Nat.Abundant`. `Nat.Deficient 0` is false, not junk; same open design
  question as for `Nat.Pseudoperfect`, `Nat.Abundant`, `Nat.Weird`.
- `Ordinal.nfpFamily` ([mirror](../WellDefinedMathlib/Mathlib/SetTheory/Ordinal/FixedPoint.lean)):
  tagged `∀ i, IsNormal (f i)` and boundedness of the reachable values. The docstring documents
  the supremum for any family; normality is added for consistency with `nfp`. Drop it to keep
  only the boundedness (the `iSup` junk).
- `Ordinal.derivFamily` ([mirror](../WellDefinedMathlib/Mathlib/SetTheory/Ordinal/FixedPoint.lean)):
  tagged as `nfpFamily` (normality and boundedness for every starting point). The docstring says
  it is defined for all functions satisfying its recursion equations.
- `UniformSpace.Completion.extension` ([mirror](../WellDefinedMathlib/Mathlib/Topology/UniformSpace/Completion.lean)):
  the docstring documents an arbitrary constant for non-uniformly continuous `f`. Adds
  `CompleteSpace β` as for `CauchyFilter.extend` (without it the extension is a junk
  `limUnder`); `T0Space β` is left out. `extension₂` is tagged the same way (without a separate
  entry).
- `ContinuousLinearMap.inCoordinates` ([mirror](../WellDefinedMathlib/Mathlib/Topology/VectorBundle/Basic.lean)):
  tagged `x ∈ (trivializationAt F E x₀).baseSet, y ∈ (trivializationAt F' E' y₀).baseSet`. The
  docstring says it is defined everywhere on purpose (hom-bundles of pulled back bundles), but
  outside the base sets it composes with the junk `0` of `continuousLinearMapAt`/`symmL`. Drop the
  tag if the "defined everywhere" convention is accepted (then also for `inTangentCoordinates`).
- `lineDerivWithin` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/LineDeriv/Basic.lean)):
  tagged `LineDifferentiableWithinAt 𝕜 f s x v`, as `derivWithin`. No uniqueness hypothesis (the
  module deliberately has no line analogue of `UniqueDiffWithinAt`), so the derivative within `s`
  need not be unique.
- `iteratedDeriv` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean)):
  tagged `ContDiffAt 𝕜 n f x`. Undocumented junk: `iteratedDeriv n f = deriv^[n] f` inherits the
  `deriv` junk `0`. `ContDiffAt` is sufficient but stronger than needed (exact: the lower
  derivatives are differentiable near `x` and the `(n-1)`-st at `x`); relax it if too strict.
- `iteratedDerivWithin` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean)):
  tagged `ContDiffWithinAt 𝕜 n f s x, UniqueDiffOn 𝕜 s, x ∈ s` (the hypotheses of
  `iteratedDerivWithin_eq_iteratedDeriv`). Unlike `derivWithin`, uniqueness is required because the
  module docstring says it "only behaves well" with it. Stronger than needed, as `iteratedDeriv`.
- `padicValNat` ([mirror](../WellDefinedMathlib/Mathlib/Data/Nat/PadicValNat.lean)): tagged
  `p ≠ 1, n ≠ 0`. The docstring documents `0` for `n = 0` or `p = 1`, where every power divides
  (the honest value is `⊤`, as `emultiplicity`). Drop the tag to accept the default.
- `multiplicity` ([mirror](../WellDefinedMathlib/Mathlib/RingTheory/Multiplicity.lean)): tagged
  `FiniteMultiplicity a b`. The docstring documents `0` instead of `⊤` for infinite multiplicity
  (as `ENat.toNat`), e.g. `multiplicity a 0 = 0` and `0` for units `a`. Drop the tag to accept the
  documented truncation.
- `mfderivWithin`, `tangentMapWithin` ([mirror](../WellDefinedMathlib/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean)):
  tagged `MDifferentiableWithinAt I I' f s x` (at `p.proj` for `tangentMapWithin`), the
  undocumented non-differentiable junk `0`. No `UniqueMDiffWithinAt I s x`, as for
  `fderivWithin` and `mlieBracketWithin`; without it the derivative within `s` is not unique.
- `Monoid.exponent`, `AddMonoid.exponent` ([mirror](../WellDefinedMathlib/Mathlib/GroupTheory/Exponent.lean)):
  tagged `Monoid.ExponentExists G` (`AddMonoid.ExponentExists G`). The docstrings document `0`
  "by convention" if no exponent exists. As for `orderOf`, `0` is also the generator of
  `{n | ∀ g, g ^ n = 1}` (`exponent_dvd_iff_forall_pow_eq_one` holds unconditionally); drop the
  tags to accept that reading.
- `Polynomial.cyclotomic` ([mirror](../WellDefinedMathlib/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean)):
  tagged `n ≠ 0`. `cyclotomic 0 R = 1` is a separate, undocumented case of the definition; there
  are no primitive `0`-th roots of unity, and `∏ d ∈ n.divisors, cyclotomic d R = X ^ n - 1` fails
  for `n = 0`. Drop the tag to read `1` as the empty product (as `cyclotomic' 0 R = 1`).
- `MeasureTheory.Measure.prod` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Measure/Prod.lean)):
  tagged `SFinite ν`. The docstring says it is "defined for arbitrary measures" (as
  `bind μ fun x => map (Prod.mk x) ν`), but without `SFinite ν` the kernel need not be measurable
  and `prod_prod` fails, and all of its API assumes it. Drop the tag to accept the documented
  definition; strengthen it to `SFinite μ` too for the symmetric (Fubini) product.
- `jacobiSym` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/LegendreSymbol/JacobiSymbol.lean)):
  tagged `Odd b`. The module docstring documents the product of Legendre symbols over all prime
  factors, which "gives less meaningful values" for even `b` (`J(a | 0) = 1`). Drop the tag to
  accept this extension.
- `qrSign` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/LegendreSymbol/JacobiSymbol.lean)):
  tagged `Odd m, Odd n`. It is the sign `(-1) ^ (m / 2 * (n / 2))` of quadratic reciprocity only
  for odd arguments; otherwise it is `J(χ₄ m | n)` (possibly `0`), though `mul_left` holds for all
  `m`. Drop the tag to read it as the bimultiplicative map `J(χ₄ m | n)`.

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
