import Mathlib.NumberTheory.NumberField.DirichletDensity
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.DirichletDensity`

Mirror of `Mathlib.NumberTheory.NumberField.DirichletDensity` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.NumberField.DirichletDensity`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def NumberField.Set.primeIdealZetaSum.{u_1} {K : Type u_1} [Field K] [NumberField K]
--|    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
--|    (s : ℝ) : ℝ
--|   The partial Dirichlet series $\sum_{\mathfrak p \in S} \operatorname{N} \mathfrak p^{-s}$.
-- A `tsum`: `0` if the series diverges.
declare_well_defined {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (s : ℝ) :
  NumberField.Set.primeIdealZetaSum S s if
    Summable fun p : S => (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s)

--| def NumberField.Set.HasDirichletDensity.{u_1} {K : Type u_1} [Field K] [NumberField K]
--|    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
--|    (δ : ℝ) : Prop
--|   `S` has Dirichlet density `δ` when the ratio of the partial sum over `S` to the sum over all
--|   nonzero prime ideals, $$ \frac{\sum_{\mathfrak p \in S} \operatorname{N} \mathfrak p^{-s}}
--|   {\sum_{\mathfrak p} \operatorname{N} \mathfrak p^{-s}}, $$ tends to `δ` as $s \to 1^+$.
-- total

--| def NumberField.Set.dirichletDensity.{u_1} {K : Type u_1} [Field K] [NumberField K]
--|    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) : ℝ
--|   The Dirichlet density of `S` as a real number, taking the junk value `0` when `S` has no
--|   density. As with `tsum`, this value only has content when `S` has a density; the genuine
--|   statement that `S` has density `0` is `HasDirichletDensity S 0`.
declare_well_defined {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    NumberField.Set.dirichletDensity S if ∃ δ, NumberField.Set.HasDirichletDensity S δ

/-! ## Tags of operations not declared in this module -/
