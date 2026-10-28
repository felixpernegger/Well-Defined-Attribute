import Mathlib.NumberTheory.Height.NumberField
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.CircleIntegral
import WellDefinedMathlibNew.Mathlib.NumberTheory.Height.Basic
import WellDefinedMathlibNew.Mathlib.RingTheory.Discriminant
import WellDefinedMathlibNew.Mathlib.RingTheory.MvPolynomial.Homogeneous
import WellDefinedMathlibNew.Mathlib.RingTheory.RamificationInertia.Inertia
import WellDefinedMathlibNew.Mathlib.RingTheory.RamificationInertia.Ramification
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Continuum

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Height.NumberField`

Mirror of `Mathlib.NumberTheory.Height.NumberField` (see `new/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.Height.NumberField`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined trusted {K : Type*} [Field K] [CharZero K] (x : K) :
    NumberField.absMulHeight₁ x if IsIntegral ℚ x

--| def NumberField.absLogHeight₁.{u_2} {K : Type u_2} [Field K] [CharZero K] (x : K) : ℝ
--|   The absolute logarithmic height of an algebraic number. This is defined for elements of any
--|   field of characteristic zero, with a junk value of `0` if the element is not algebraic.
declare_well_defined trusted {K : Type*} [Field K] [CharZero K] (x : K) :
    NumberField.absLogHeight₁ x if IsIntegral ℚ x

/-! ## Tags of operations not declared in this module -/
