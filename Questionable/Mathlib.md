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
- `Matrix.inv` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean)):
  `A⁻¹` tagged `IsUnit A.det`. The docstring documents `A⁻¹ = 0` for a singular `A`. Found
  missing by the LeanTriathlon benchmark (`BauerFike`'s condition number).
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
- `Module.rankAtStalk` ([mirror](../WellDefinedMathlib/Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean)):
  tagged `Module.rank Rₚ Mₚ < ℵ₀`. Undocumented: it is `Module.finrank` of the stalk and inherits
  its convention `0` for infinite rank. Its API assumes `Module.Finite R M`; drop the tag together
  with that of `Module.finrank`.
- `InnerProductGeometry.angle` ([mirror](../WellDefinedMathlib/Mathlib/Geometry/Euclidean/Angle/Unoriented/Basic.lean)):
  tagged `x ≠ 0, y ≠ 0`. The docstring documents `π / 2` if either vector is `0`, where there is no
  angle. `EuclideanGeometry.angle` with coincident points inherits it, and some statements use the
  value on purpose (e.g. `angle_zero_left`); drop the tag to accept the convention.
- `Rat.toNNRat` ([mirror](../WellDefinedMathlib/Mathlib/Data/NNRat/Defs.lean)): tagged
  `0 ≤ q`. The docstring documents the clamp to `0`, as for `Real.toNNReal`. Drop the tag, together
  with those of `Real.toNNReal`, `Nat.floor` and `ENNReal.ofReal`, if clamps should count as defined.
- `MeasureTheory.pdf.uniformPDF` ([mirror](../WellDefinedMathlib/Mathlib/Probability/Distributions/Uniform.lean)):
  tagged `μ s ≠ 0, μ s ≠ ⊤`. Undocumented: in these cases there is no uniform distribution on `s`
  (`μ[|s]` is the measure `0`), and the formula `(μ s)⁻¹` on `s` (`∞` resp. `0`) is only an a.e.
  density of that junk measure. Drop the tag to read it as the density of `μ[|s]` in all cases.
- `Real.qaryEntropy` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean)):
  tagged `0 ≤ p, p ≤ 1, 2 ≤ q`. The docstring only names `p ∈ [0,1]` as the usual domain; `2 ≤ q`
  is added because for `q ≤ 1` there are no outcomes besides `1` (`log (q - 1 : ℤ)` is `log 0` or
  `log (-1)`). It also excludes the honest `q = 1, p = 0`; drop `2 ≤ q` to keep only the documented
  domain.
- `ProbabilityTheory.covarianceBilin` ([mirror](../WellDefinedMathlib/Mathlib/Probability/Moments/CovarianceBilin.lean)):
  tagged as `covarianceBilinDual`: `MemLp id 2 μ` (junk `0`, `covarianceBilin_of_not_memLp`) plus
  `IsFiniteMeasure μ` and `CompleteSpace E`, the hypotheses of `covarianceBilin_apply`. Drop the
  latter two together with those of `covarianceBilinDual` if too restrictive.
- `Finset.expect` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/BigOperators/Expect.lean)):
  tagged `s.Nonempty`. The docstring documents `0` for the empty finset, which has no average.
  Statements like `𝔼 i, f i` over a `Fintype` usually come with `Nonempty`; drop the tag to accept
  the convention.
- `Order.succ` ([mirror](../WellDefinedMathlib/Mathlib/Order/SuccPred/Basic.lean)): tagged
  `¬IsMax a`. The docstring documents `succ a = a` for maximal `a`, a clamp where no successor
  exists (`Fin.last`). In `ℕ∞` the value `succ ⊤ = ⊤` is honest. Drop the tag to accept the clamp.
- `Order.pred` ([mirror](../WellDefinedMathlib/Mathlib/Order/SuccPred/Basic.lean)): tagged
  `¬IsMin a`. The docstring documents `pred a = a` for minimal `a` (`pred 0 = 0` in `ℕ`), a clamp
  where no predecessor exists. Drop the tag to accept the clamp.
- `Ring.inverse` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/GroupWithZero/Units/Basic.lean)):
  tagged `IsUnit x`. The docstring documents `0` for non-units, like `x / 0 = 0`. Drop the tag to
  accept the convention.
- `Submodule.spanFinrank` ([mirror](../WellDefinedMathlib/Mathlib/Algebra/Module/SpanRank.lean)):
  tagged `p.FG`. The docstring documents `0` if no finite generating set exists, as
  `Module.finrank`.
- `ProbabilityTheory.Kernel.withDensity` ([mirror](../WellDefinedMathlib/Mathlib/Probability/Kernel/WithDensity.lean)):
  tagged `Measurable (Function.uncurry f)`. The docstring documents the kernel `0` otherwise, as
  for `Kernel.map` (tagged `Measurable f`).
- `LinearEquiv.det` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/Determinant.lean)):
  tagged `Module.Free R M, Module.Finite R M`, as `LinearMap.det`, whose documented `1` without a
  finite basis it inherits. Drop it together with the tag of `LinearMap.det`.
- `LinearMap.det` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/Determinant.lean)):
  tagged `Module.Free A M, Module.Finite A M` (equivalent to the existence of a finite basis). The
  docstring documents `1` if there is no finite basis, where there is no determinant. Drop the
  tag to accept the convention (`1` keeps `det` a monoid hom).
- `gradientWithin` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/Gradient/Basic.lean)):
  tagged `DifferentiableWithinAt 𝕜 f s x`, as `fderivWithin`, from which it is built. No
  `UniqueDiffWithinAt 𝕜 s x`, so the gradient within `s` need not be unique.
- `MeasureTheory.Measure.comap` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Measure/Comap.lean)):
  tagged `Function.Injective f` and null measurability of the images of measurable sets (the
  condition of `comap_undef`). The docstring documents the zero measure for non-injective `f`;
  drop the injectivity part to accept it.
- `MeasureTheory.Measure.comapₗ` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Measure/Comap.lean)):
  tagged as `comap`, with measurable instead of null measurable images (its own `dite`
  condition). The docstring documents `0` for non-injective `f` and calls it auxiliary.
- `EuclideanGeometry.oangle` ([mirror](../WellDefinedMathlib/Mathlib/Geometry/Euclidean/Angle/Oriented/Affine.lean)):
  tagged `p₁ ≠ p₂, p₃ ≠ p₂`. The docstring documents `0` if either point equals `p₂`, where there
  is no angle. `Orientation.oangle` is tagged `x ≠ 0, y ≠ 0` for the same documented `0`. Drop
  both tags to accept the convention.
- `minpoly` ([mirror](../WellDefinedMathlib/Mathlib/FieldTheory/Minpoly/Basic.lean)): tagged
  `IsIntegral A x`. The docstring documents `0` for non-integral `x`. Over a field `0` also
  generates the (zero) annihilating ideal, as `orderOf`; drop the tag to accept that reading.
- `Ideal.ramificationIdx'` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/RamificationInertia/Ramification.lean)):
  tagged `BddAbove {n : ℕ | Ideal.map (algebraMap R S) p ≤ P ^ n}`. The docstring documents `0`
  if there is no largest such `n` (e.g. `p = ⊥`), where the honest value is `⊤`. No primality
  of `P` is required: the largest exponent is meaningful for any `P`.
- `Real.negMulLog` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean)):
  tagged `0 ≤ x`. Undocumented: for `x < 0` the value `-x * log |x|` inherits the `Real.log`
  junk, though `negMulLog_mul` holds for all reals. `0` at `0` is the continuous extension. Drop
  the tag to accept the `log |x|` extension.
- `MeasureTheory.SimpleFunc.restrict` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Function/SimpleFunc.lean)):
  tagged `MeasurableSet s`. The docstring documents `f.restrict s = const α 0` for non-measurable
  `s`, which is not the restriction `s.indicator f` (no simple function is). Drop the tag to accept
  the documented value.
- `RootPairing.pairingIn` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/RootSystem/IsValuedIn.lean)):
  tagged `Function.Injective (algebraMap S R)`. The value is a chosen preimage of `P.pairing i j`,
  and the docstring says it is "uniquely-defined only when the map `S → R` is injective". Any choice
  is still a preimage (as `ZMod.cast` picks a representative); drop the tag to accept that.
- `RootPairing.coxeterWeightIn` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/RootSystem/IsValuedIn.lean)):
  tagged `Function.Injective (algebraMap S R)`, as `pairingIn` (its docstring has the same caveat).
  Drop it together with the tag of `pairingIn`.
- `LSeries` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/LSeries/Basic.lean)): tagged
  `LSeriesSummable f s`. The docstring documents `0` where the series does not converge
  (absolutely), the `tsum` junk; it is not the analytic continuation.
- `ProbabilityTheory.evariance` ([mirror](../WellDefinedMathlib/Mathlib/Probability/Moments/Variance.lean)):
  tagged `AEStronglyMeasurable X μ, IsFiniteMeasure μ`. Undocumented: the centering `μ[X]` is the
  Bochner junk `0` for non-integrable `X`, which is harmless (honest `∞`) for finite `μ` and a.e.
  strongly measurable `X`. The condition is sufficient, not exact (exact: `Integrable X μ ∨ ¬MemLp X
  2 μ` and measurability); drop the tag to read the value as the documented formula.
- `logDeriv` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Calculus/LogDeriv.lean)): tagged
  `DifferentiableAt 𝕜 f x, f x ≠ 0`. The docstring documents `0` where `f` is not differentiable;
  the division by `f x = 0` is undocumented junk.
- `LucasLehmer.lucasLehmerResidue` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/LucasLehmer.lean)):
  tagged `1 < p`, the hypothesis of `residue_eq_zero_iff_sMod_eq_zero`. The docstring says
  `s p (p-2)`, which uses the truncated `p - 2 = 0` for `p < 2` (`p = 1` passes the test though
  `mersenne 1 = 1` is not prime). Drop the tag to accept the literal formula.
- `AddAction.period` ([mirror](../WellDefinedMathlib/Mathlib/Dynamics/PeriodicPts/Defs.lean)):
  tagged `∃ n > 0, n • m +ᵥ a = a`. The docstring documents `0` if no such `n` exists, as
  `addOrderOf`; drop the tag together with the one of `addOrderOf`.
- `Function.minimalPeriod` ([mirror](../WellDefinedMathlib/Mathlib/Dynamics/PeriodicPts/Defs.lean)):
  tagged `x ∈ Function.periodicPts f`. The docstring documents `0` for non-periodic points, as
  `orderOf` (`0` also generates `{n | IsPeriodicPt f n x}`); drop the tag with that of `orderOf`.
- `Function.periodicOrbit` ([mirror](../WellDefinedMathlib/Mathlib/Dynamics/PeriodicPts/Defs.lean)):
  tagged `x ∈ Function.periodicPts f`. The docstring documents the empty cycle for non-periodic
  points, whose orbit is infinite. Drop the tag to accept the documented value.
- `MulAction.period` ([mirror](../WellDefinedMathlib/Mathlib/Dynamics/PeriodicPts/Defs.lean)):
  tagged `∃ n > 0, m ^ n • a = a`. The docstring documents `0` if no such `n` exists, as
  `orderOf`; drop the tag together with the one of `orderOf`.
- `MeasureTheory.Measure.real` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean)):
  tagged `μ s ≠ ⊤`. The docstring documents that infinite measure sets are mapped to `0`, the
  `ENNReal.toReal` junk. Most uses carry `IsFiniteMeasure μ`; drop the tag with that of
  `ENNReal.toReal`.
- `CFC.rpow` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean)):
  tagged `0 ≤ a, y < 0 → IsUnit a`. Undocumented `cfc` junk; for `y < 0` invertibility is
  stronger than the continuity condition of `cfc` (an isolated `0` in the spectrum gives a
  continuous function and a pseudo-inverse power with `0 ^ y = 0`). Weaken to `0 ≤ a` plus
  `ContinuousOn` of the power on the spectrum if that value should count.
- `CFC.nnrpow` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean)):
  tagged `0 ≤ a, y ≠ 0`. The module documents `nnrpow a 0 = 0` (the `cfcₙ` junk for a function
  with `f 0 ≠ 0`), whereas `a ^ 0` should be `1`. In non-unital algebras there is no `1`; drop
  `y ≠ 0` to accept the documented value.
- `Algebra.trdeg` ([mirror](../WellDefinedMathlib/Mathlib/RingTheory/AlgebraicIndependent/Basic.lean)):
  tagged `Function.Injective (algebraMap R A)`. Undocumented: without injectivity there is no
  algebraically independent set and the supremum is `0` (`trdeg_eq_zero_of_not_injective`). Drop
  the tag to read it as the supremum `⊥` of no cardinals (as `SimpleGraph.extremalNumber`).
- `InformationTheory.klDiv` ([mirror](../WellDefinedMathlib/Mathlib/InformationTheory/KullbackLeibler/Basic.lean)):
  tagged `IsFiniteMeasure μ, IsFiniteMeasure ν`. The documented `∞` cases are honest, but the
  correction `ν.real univ - μ.real univ` is junk for infinite measures, and the module only
  extends the divergence to finite measures. `IsFiniteMeasure ν` alone would suffice (for finite
  `ν`, `μ ≪ ν` and integrable `llr` force `μ` to be finite); `klDiv μ μ = 0` holds for σ-finite
  `μ`, so drop the tag if that extension counts.
- `Submodule.toLinearPMap` ([mirror](../WellDefinedMathlib/Mathlib/LinearAlgebra/LinearPMap.lean)):
  tagged `∀ x : E × F, x ∈ g → x.fst = 0 → x.snd = 0` (`g` is a graph). The docstring documents
  the zero map on `g.map (fst)` when `g` is not a graph. Drop the tag to accept the documented
  value.
- `Subgroup.relIndex`, `AddSubgroup.relIndex` ([mirror](../WellDefinedMathlib/Mathlib/GroupTheory/Index.lean)):
  tagged `H.IsFiniteRelIndex K`. The docstrings document `0` for infinite relative index, the
  `Nat.card` convention. Many lemmas (`relIndex_mul_index`, `relIndex_mul_relIndex`) hold
  unconditionally with it; drop the tags, together with those of `index`, to accept it.
- `Subgroup.index`, `AddSubgroup.index` ([mirror](../WellDefinedMathlib/Mathlib/GroupTheory/Index.lean)):
  tagged `H.FiniteIndex`. The docstrings document `0` for infinite index, as `Nat.card` (tagged
  `Finite α`). Statements like `relIndex_mul_index` and `index_dvd_of_le` hold unconditionally
  with this convention; drop the tags to accept it.
- `Metric.hausdorffDist` ([mirror](../WellDefinedMathlib/Mathlib/Topology/MetricSpace/HausdorffDistance.lean)):
  tagged `hausdorffEDist s t ≠ ⊤`. The docstring documents `0` "arbitrarily" when no `r` works
  (unbounded distance, or exactly one set empty), as `ENNReal.toReal ∞ = 0`. Drop the tag to
  accept the documented default.
- `MeasureTheory.Measure.tilted` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Measure/Tilted.lean)):
  tagged `Integrable (fun x => exp (f x)) μ`. The docstring documents `0` otherwise, where
  `exp ∘ f` cannot be normalised (the Bochner junk `∫ = 0`). Drop the tag to accept it.
- `MeasureTheory.pdf` ([mirror](../WellDefinedMathlib/Mathlib/Probability/Density.lean)):
  tagged `HasPDF X ℙ μ`. The docstring defines it as the Radon–Nikodym derivative of `map X ℙ`,
  which is junk `0` without a Lebesgue decomposition or for non-measurable `X`; `HasPDF` also asks
  `map X ℙ ≪ μ`, without which it is not a density of `X`. Weaken it to
  `AEMeasurable X ℙ, (map X ℙ).HaveLebesgueDecomposition μ` to follow `rnDeriv` only.
- `Associates.count` ([mirror](../WellDefinedMathlib/Mathlib/RingTheory/UniqueFactorizationDomain/FactorSet.lean)):
  tagged `Irreducible p, s ≠ ⊤`. The docstring documents `0` for reducible `p`, which is the number
  of occurrences in a multiset of irreducibles but not a multiplicity; `count p ⊤ = 0` (the factor
  set of `0`) is undocumented junk as for `bcount`. Drop `Irreducible p` to read `count` as counting
  occurrences.
- `MeasureTheory.Measure.pi` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Constructions/Pi.lean)):
  tagged `∀ i, SigmaFinite (μ i)`. The module docstring calls it the product of σ-finite measures;
  the definition (the measure of the maximal outer measure bounded on boxes) applies to any
  measures, but `pi_pi` and the whole API assume σ-finiteness. Same question as `Measure.prod`;
  drop the tag to accept the maximal product.
- `MeasureTheory.Measure.tprod` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Constructions/Pi.lean)):
  tagged `∀ i ∈ l, SFinite (μ i)`, because it iterates `Measure.prod`, which is tagged
  `SFinite ν`. Drop it together with the tag of `Measure.prod`.
- `ContinuousLinearMap.inverse` ([mirror](../WellDefinedMathlib/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Invertible.lean)):
  tagged `f.IsInvertible`. The docstring documents `0` for non-invertible `f` ("somewhat ad hoc"),
  as `Ring.inverse`. Drop the tag to accept the convention.
- `meromorphicTrailingCoeffAt` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/Meromorphic/TrailingCoefficient.lean)):
  tagged `MeromorphicAt f x`. The docstring documents `0` for non-meromorphic `f`. The documented
  `0` at infinite order (locally zero `f`) is kept as the trailing coefficient of `0`; add
  `meromorphicOrderAt f x ≠ ⊤` to count it as junk.
- `Finset.dens` ([mirror](../WellDefinedMathlib/Mathlib/Data/Finset/Density.lean)): tagged
  `Nonempty α`. Undocumented: in an empty type the only finset is `∅` and its density is
  `0 / 0 = 0`, not a proportion (`dens_univ = 1` needs `Nonempty α`). Questionable because the
  edge case is degenerate and `0` is harmless; drop the tag to accept it.
- `Ordinal.pred` ([mirror](../WellDefinedMathlib/Mathlib/SetTheory/Ordinal/Arithmetic.lean)):
  tagged `∃ b, a = Order.succ b`. The docstring documents `pred a = a` for limit ordinals.
- `EReal.inv` ([mirror](../WellDefinedMathlib/Mathlib/Data/EReal/Inv.lean)): tagged `a ≠ 0`. The
  docstring documents `0⁻¹ = 0`, chosen for `(a * b)⁻¹ = a⁻¹ * b⁻¹`.
- `Complex.cpow` ([mirror](../WellDefinedMathlib/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean)):
  tagged `x = 0 → y = 0 ∨ 0 < y.re`. The docstring documents `0 ^ y = 0` for `y ≠ 0`, which is
  the limit only for `0 < re y`.
- Notation on concrete carriers, in the tail sections of
  [NNReal](../WellDefinedMathlib/Mathlib/Basic/NNReal/Defs.lean),
  [ENNReal](../WellDefinedMathlib/Mathlib/Basic/ENNReal/Basic.lean),
  [EReal](../WellDefinedMathlib/Mathlib/Data/EReal/Basic.lean),
  [EReal.Operations](../WellDefinedMathlib/Mathlib/Data/EReal/Operations.lean),
  [PNat](../WellDefinedMathlib/Mathlib/Data/PNat/Basic.lean) and
  [Ordinal](../WellDefinedMathlib/Mathlib/SetTheory/Ordinal/Arithmetic.lean): truncated
  subtraction in `ℝ≥0`, `ℝ≥0∞`, `ℕ+` and `Ordinal`, and `0 / 0`, `∞ / ∞`, `⊤ + ⊥`, `⊤ - ⊤` in
  `ℝ≥0∞` and `EReal`, are documented conventions tagged as junk (as `Nat.sub` in core).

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
- `Height.mulHeight`, `Height.logHeight` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/Height/Basic.lean)):
  add `Finite ι`. The docstring speaks of tuples, and Mathlib's lemmas assume `[Finite ι]`; for
  infinite `ι` the sups `⨆ i, v (x i)` can be unbounded (junk `0`). Bounded families, e.g.
  finitely supported ones (`Finsupp.logHeight` uses `mulHeight ⇑x` over all of `α`), are honest
  without it; drop it to accept them.
- `cauchyPowerSeries` ([mirror](../WellDefinedMathlib/Mathlib/MeasureTheory/Integral/CircleIntegral.lean)):
  adds `R ≠ 0`. For `R = 0` the series is `0` whatever `f` is (the integrand's junk `0⁻¹` is
  integrated over a point), not a power series of `f`; Mathlib's results need `0 < R`. Unlike
  `circleIntegral`, whose value `0` over a point is honest. Drop it to accept the zero series.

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

- `Summable` ([mirror](../WellDefinedMathlib/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean)):
  `f` is only needed cofinitely (`∀ᶠ x in cofinite, DefinedAt f x`). Finitely many terms do not
  change summability in topological groups (`Summable.congr_cofinite`), but they can in a
  general topological monoid. The alternative is the old behaviour: `f` everywhere.
- `Ideal.inertiaDeg` ([mirror](../WellDefinedMathlib/Mathlib/RingTheory/RamificationInertia/Inertia.lean)):
  only `q.IsPrime`, the documented junk. The `finrank` junk `0` of an infinite residue field
  extension is not excluded: the `Algebra` instance between the residue fields is a local `letI`
  of the definition, so the condition is awkward to state.
- `Ideal.ramificationIdx` ([mirror](../WellDefinedMathlib/Mathlib/RingTheory/RamificationInertia/Ramification.lean)):
  only `q.IsPrime`, the documented junk. The `ENat.toNat` junk `0` of an infinite length is not
  excluded: the length is of a localization at `q` that needs `q.IsPrime` as an instance.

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
  `Archive/AUDIT.md` §4.
- `NumberField.absMulHeight₁` ([mirror](../WellDefinedMathlib/Mathlib/NumberTheory/Height/NumberField.lean)):
  the docstring says the junk value is `0`, but the code returns `1`, so `absLogHeight₁` gets `0`.
