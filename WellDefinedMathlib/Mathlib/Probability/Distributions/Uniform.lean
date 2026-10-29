module

public import Mathlib.Probability.Distributions.Uniform
import all Mathlib.Probability.Distributions.Uniform
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Probability.Distributions.Bernoulli
public import WellDefinedMathlib.Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Well-definedness tags for `Mathlib.Probability.Distributions.Uniform`

Mirror of `Mathlib.Probability.Distributions.Uniform` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Probability.Distributions.Uniform`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.pdf.IsUniform.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
--|    {Ω : Type u_2} {x✝ : MeasurableSpace Ω} (X : Ω → E) (s : Set E)
--|    (P : MeasureTheory.Measure Ω) (μ : MeasureTheory.Measure E := by volume_tac) : Prop
--|   A random variable `X` has uniform distribution on `s` if its push-forward measure is `(μ s)⁻¹
--|   • μ.restrict s`.
-- total

--| def MeasureTheory.pdf.uniformPDF.{u_1} {E : Type u_1} [MeasurableSpace E] (s : Set E)
--|    (x : E) (μ : MeasureTheory.Measure E := by volume_tac) : ENNReal
--|   The density of the uniform measure on a set with respect to itself. This allows us to abstract
--|   away the choice of random variable and probability space.
-- Questionable: undocumented: for `μ s = 0` or `μ s = ∞` there is no uniform
-- distribution on `s` (`μ[|s] = 0`); the value (`∞` resp. `0` on `s`) is only an a.e. density of
-- the junk measure `0`.
declare_well_defined {E : Type*} [MeasurableSpace E] (s : Set E) (x : E)
    (μ : MeasureTheory.Measure E) :
  MeasureTheory.pdf.uniformPDF s x μ if [μ s ≠ 0, μ s ≠ ⊤]

--| def PMF.uniformOfFinset.{u_1} {α : Type u_1} (s : Finset α) (hs : s.Nonempty) : PMF α
--|   Uniform distribution taking the same non-zero probability on the nonempty finset `s`
-- total

--| def PMF.uniformOfFintype.{u_2} (α : Type u_2) [Fintype α] [Nonempty α] : PMF α
--|   The uniform pmf taking the same uniform value on all of the fintype `α`
-- total

--| def PMF.ofMultiset.{u_1} {α : Type u_1} (s : Multiset α) (hs : s ≠ 0) : PMF α
--|   Given a non-empty multiset `s` we construct the `PMF` which sends `a` to the fraction of
--|   elements in `s` that are `a`.
-- total

/-! ## Tags of operations not declared in this module -/
