module

public import Mathlib.Basic.ENNReal.Basic
import all Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.NNReal.Defs

/-!
# Well-definedness tags for `Mathlib.Basic.ENNReal.Basic`

Mirror of `Mathlib.Basic.ENNReal.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Basic.ENNReal.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ENNReal : Type
--|   The extended nonnegative real numbers. This is usually denoted [0, ∞], and is relevant as the
--|   codomain of a measure.
-- total

--| def ENNReal.ofNNReal : NNReal → ENNReal
--|   Coercion from `ℝ≥0` to `ℝ≥0∞`.
-- total

--| instance ENNReal.instCoeNNReal : Coe NNReal ENNReal

--| instance ENNReal.instZero : Zero ENNReal

--| instance ENNReal.instOne : One ENNReal

--| instance ENNReal.instBot : Bot ENNReal

--| instance ENNReal.instLE : LE ENNReal

--| instance ENNReal.instPartialOrder : PartialOrder ENNReal

--| instance ENNReal.instSemilatticeSup : SemilatticeSup ENNReal

--| instance ENNReal.instAdd : Add ENNReal

--| instance ENNReal.instDistribLattice : DistribLattice ENNReal

--| instance ENNReal.instTop : Top ENNReal

--| instance ENNReal.instAddCommMonoidWithOne : AddCommMonoidWithOne ENNReal

--| instance ENNReal.instOrderBot : OrderBot ENNReal

--| instance ENNReal.instOrderTop : OrderTop ENNReal

--| instance ENNReal.instBoundedOrder : BoundedOrder ENNReal

--| instance ENNReal.instMin : Min ENNReal

--| instance ENNReal.instMax : Max ENNReal

--| instance ENNReal.instCommSemiring : CommSemiring ENNReal

--| instance ENNReal.instCompleteLinearOrder : CompleteLinearOrder ENNReal

--| instance ENNReal.instAddCommMonoid : AddCommMonoid ENNReal

--| instance ENNReal.instLinearOrder : LinearOrder ENNReal

--| instance ENNReal.instSub : Sub ENNReal

--| instance ENNReal.instLinearOrderedAddCommMonoidWithTop :
--|    LinearOrderedAddCommMonoidWithTop ENNReal

--| instance ENNReal.instInv : Inv ENNReal

--| instance ENNReal.instDivInvMonoid : DivInvMonoid ENNReal

--| instance ENNReal.instUniqueAddUnits : Unique (AddUnits ENNReal)

--| def ENNReal.recTopCoe.{u_2} {C : ENNReal → Sort u_2} (top : C ⊤)
--|    (coe : (x : NNReal) → C ↑x) (x : ENNReal) : C x
--|   A version of `WithTop.recTopCoe` that uses `ENNReal.ofNNReal`.
-- total

--| instance ENNReal.instNNRatCast : NNRatCast ENNReal

--| def ENNReal.toNNReal : ENNReal → NNReal
--|   `toNNReal x` returns `x` if it is real, otherwise 0.
-- Questionable: `toNNReal ∞ = 0` is documented, but `∞` is not a real number.
declare_well_defined (x : ENNReal) : x.toNNReal if x ≠ ⊤

--| def ENNReal.toReal (a : ENNReal) : ℝ
--|   `toReal x` returns `x` if it is real, `0` otherwise.
-- Questionable: `toReal ∞ = 0` is documented, but `∞` is not a real number.
declare_well_defined (x : ENNReal) : x.toReal if x ≠ ⊤

--| def ENNReal.ofReal (r : ℝ) : ENNReal
--|   `ofReal x` returns `x` if it is nonnegative, `0` otherwise.
-- Questionable: `ofReal x = 0` for negative `x` is documented: a clamp, as `Nat.floor`.
declare_well_defined (x : ℝ) : ENNReal.ofReal x if 0 ≤ x

--| def ENNReal.neTopEquivNNReal : ↑{a | a ≠ ⊤} ≃ NNReal
--|   The set of numbers in `ℝ≥0∞` that are not equal to `∞` is equivalent to `ℝ≥0`.
-- total

--| def ENNReal.ofNNRealHom : NNReal →+* ENNReal
--|   Coercion `ℝ≥0 → ℝ≥0∞` as a `RingHom`.
-- total

/-! ## Tags of operations not declared in this module -/

-- Questionable: truncated subtraction is documented, and `∞ - ∞ = 0` (as `ℕ∞`).
declare_well_defined (a b : ENNReal) : a - b if [b ≤ a, b ≠ ⊤]

-- Questionable: `0 / 0 = 0` and `∞ / ∞ = 0` (via `∞⁻¹ = 0`, `0 * ∞ = 0`) are indeterminate
-- forms; `a / 0 = ∞` for `a ≠ 0` is the honest extended value.
declare_well_defined (a b : ENNReal) : a / b if [a = 0 → b ≠ 0, a = ⊤ → b ≠ ⊤]

-- Overtagging fix: `ℝ≥0∞` is a complete lattice: `sSup`, `sInf`, `iSup` and `iInf` of all sets and
-- families are meaningful (`sSup ∅ = ⊥`), so the generic conditionally-complete tags do not apply.
declare_well_defined (s : Set ENNReal) : sSup s if []
declare_well_defined (s : Set ENNReal) : sInf s if []
declare_well_defined {ι : Sort*} (f : ι → ENNReal) : iSup f if []
declare_well_defined {ι : Sort*} (f : ι → ENNReal) : iInf f if []
