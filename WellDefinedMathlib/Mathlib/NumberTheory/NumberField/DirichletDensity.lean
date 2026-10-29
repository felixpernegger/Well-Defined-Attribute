module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
import all Mathlib.NumberTheory.NumberField.DirichletDensity
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.FieldTheory.Galois.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.DirichletDensity`

Mirror of `Mathlib.NumberTheory.NumberField.DirichletDensity` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.NumberField.DirichletDensity`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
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
