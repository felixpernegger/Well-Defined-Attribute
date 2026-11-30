module

public import Mathlib.NumberTheory.Height.NumberField
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import WellDefinedMathlib.Mathlib.NumberTheory.Height.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Discriminant
public import WellDefinedMathlib.Mathlib.RingTheory.MvPolynomial.Homogeneous
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Inertia
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Ramification
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Continuum

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Height.NumberField`

Mirror of `Mathlib.NumberTheory.Height.NumberField` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.Height.NumberField`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def NumberField.multisetInfinitePlace.{u_1} (K : Type u_1) [Field K] [NumberField K] :
--|    Multiset (AbsoluteValue K ℝ)
--|   The infinite places of a number field `K` as a `Multiset` of absolute values on `K`, with
--|   multiplicity given by `InfinitePlace.mult`.
-- total

--| instance NumberField.instAdmissibleAbsValues.{u_1} {K : Type u_1} [Field K] [NumberField K] :
--|    Height.AdmissibleAbsValues K

--| def NumberField.absMulHeight₁.{u_2} {K : Type u_2} [Field K] [CharZero K] (x : K) : ℝ
--|   The absolute multiplicative height of an algebraic number. This is defined for elements of any
--|   field of characteristic zero, with a junk value of `0` if the element is not algebraic.
-- Note: the docstring says junk `0`, but the code returns `1` (so `absLogHeight₁` gets `0`).
declare_well_defined {K : Type*} [Field K] [CharZero K] (x : K) :
    NumberField.absMulHeight₁ x if IsIntegral ℚ x by
  all_goals have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional h_wd
  all_goals have : NumberField (IntermediateField.adjoin ℚ {x}) := {}
  · exact Module.rank_lt_aleph0 ℚ _
  · have : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) := Module.finrank_pos
    positivity
  · exact (Height.mulHeight₁_pos _).le
  · exact Module.rank_lt_aleph0 ℚ _
  · have : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) := Module.finrank_pos
    positivity
  · intro _; positivity

--| def NumberField.absLogHeight₁.{u_2} {K : Type u_2} [Field K] [CharZero K] (x : K) : ℝ
--|   The absolute logarithmic height of an algebraic number. This is defined for elements of any
--|   field of characteristic zero, with a junk value of `0` if the element is not algebraic.
declare_well_defined {K : Type*} [Field K] [CharZero K] (x : K) :
    NumberField.absLogHeight₁ x if IsIntegral ℚ x by
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
      IntermediateField.adjoin.finiteDimensional h_wd
    have : NumberField (IntermediateField.adjoin ℚ {x}) := {}
    simp only [NumberField.absMulHeight₁, h_wd, ↓reduceDIte]
    refine Real.rpow_pos_of_pos ?_ _
    apply Height.mulHeight₁_pos

/-! ## Tags of operations not declared in this module -/
