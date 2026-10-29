module

public import Mathlib.NumberTheory.Height.Basic
import all Mathlib.NumberTheory.Height.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Height.Basic`

Mirror of `Mathlib.NumberTheory.Height.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.Height.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Height.totalWeight.{u_1} (K : Type u_1) [Field K] [Height.AdmissibleAbsValues K] : ℕ
--|   The `totalWeight` of a field with `AdmissibleAbsValues` is the sum of the multiplicities of
--|   the archimedean places.
-- total

--| def Height.mulHeight₁.{u_1} {K : Type u_1} [Field K] [Height.AdmissibleAbsValues K]
--|    (x : K) : ℝ
--|   The multiplicative height of an element of `K`.
-- `mulHeight₁ 0 = 1` is the honest height of `0`.
-- total

--| def Height.logHeight₁.{u_1} {K : Type u_1} [Field K] [Height.AdmissibleAbsValues K]
--|    (x : K) : ℝ
--|   The logarithmic height of an element of `K`.
-- `log` of a positive height.
-- total

--| def Height.mulHeight.{u_1, u_2} {K : Type u_1} [Field K] [Height.AdmissibleAbsValues K]
--|    {ι : Type u_2} (x : ι → K) : ℝ
--|   The multiplicative height of a tuple of elements of `K`. For the zero tuple we take the junk
--|   value `1`.
-- Questionable: `Finite ι`: a tuple is finite; for infinite `ι` the sups `⨆ i, v (x i)` may be
-- unbounded (junk `0`), and Mathlib's lemmas assume `[Finite ι]`.
declare_well_defined {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    (x : ι → K) :
    Height.mulHeight x if [Finite ι, x ≠ 0] by
  all_goals first
    | exact (Function.ne_iff.1 h_wd_2).nonempty
    | exact (Set.finite_range _).bddAbove
    | (have hs : (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
          ⨆ i, v.val (x i)).HasFiniteMulSupport := by fun_prop (disch := exact h_wd_2)
       exact Set.Finite.preimage PLift.down_injective.injOn hs)

--| def Height.logHeight.{u_1, u_2} {K : Type u_1} [Field K] [Height.AdmissibleAbsValues K]
--|    {ι : Type u_2} (x : ι → K) : ℝ
--|   The logarithmic height of a tuple of elements of `K`.
-- `Finite ι`: a tuple is finite; for infinite `ι` the sups `⨆ i, v (x i)` may be unbounded (junk
-- `0`), and Mathlib's lemmas assume `[Finite ι]`.
declare_well_defined {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    (x : ι → K) :
    Height.logHeight x if [Finite ι, x ≠ 0] by
  · exact Height.mulHeight_pos x

--| def Finsupp.mulHeight.{u_1, u_4} {K : Type u_1} [Field K] [Height.AdmissibleAbsValues K]
--|    {α : Type u_4} (x : α →₀ K) : ℝ
--|   The multiplicative height of a finitely supported function.
declare_well_defined {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {α : Type*}
    (x : α →₀ K) :
    Finsupp.mulHeight x if x ≠ 0 by
  · infer_instance
  · intro h
    apply h_wd
    ext i
    by_contra hi
    exact hi (congrFun h ⟨i, Finsupp.mem_support_iff.2 hi⟩)

--| def Finsupp.logHeight.{u_1, u_4} {K : Type u_1} [Field K] [Height.AdmissibleAbsValues K]
--|    {α : Type u_4} (x : α →₀ K) : ℝ
--|   The logarithmic height of a finitely supported function.
-- trusted: false obligation, the body is `log (Height.mulHeight ⇑x)` over all of `α`, whose tag
-- asks `Finite α`; for finitely supported `x` its sups are bounded anyway (honest value)
declare_well_defined trusted {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {α : Type*}
    (x : α →₀ K) :
    Finsupp.logHeight x if x ≠ 0

/-! ## Tags of operations not declared in this module -/
