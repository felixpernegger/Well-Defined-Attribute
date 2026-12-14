module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
import all Mathlib.NumberTheory.NumberField.DirichletDensity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.RingTheory.AlgebraicIndependent.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.DirichletDensity`

The tags that can first be stated in `Mathlib.NumberTheory.NumberField.DirichletDensity` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def NumberField.Set.primeIdealZetaSum.{u_1} {K : Type u_1} [Field K] [NumberField K]
--|    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
--|    (s : ℝ) : ℝ
--|   The partial Dirichlet series $\sum_{\mathfrak p \in S} \operatorname{N} \mathfrak p^{-s}$.
-- A `tsum`: `0` if the series diverges.
declare_well_defined {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (s : ℝ) :
  NumberField.Set.primeIdealZetaSum S s if
    Summable fun p : S => (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s) by
  · exact Filter.Eventually.of_forall fun p => ⟨Nat.cast_nonneg _, fun h =>
      absurd (Ideal.absNorm_eq_zero_iff.1 (Nat.cast_eq_zero.1 h)) p.1.ne_bot⟩
  · intro h
    exact absurd (Ideal.absNorm_eq_zero_iff.1 (Nat.cast_eq_zero.1 h)) 𝔭.1.ne_bot

--| def NumberField.Set.dirichletDensity.{u_1} {K : Type u_1} [Field K] [NumberField K]
--|    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) : ℝ
--|   The Dirichlet density of `S` as a real number, taking the junk value `0` when `S` has no
--|   density. As with `tsum`, this value only has content when `S` has a density; the genuine
--|   statement that `S` has density `0` is `HasDirichletDensity S 0`.
declare_well_defined {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    NumberField.Set.dirichletDensity S if ∃ δ, NumberField.Set.HasDirichletDensity S δ

/-! ## Tags of operations not declared in this module -/
