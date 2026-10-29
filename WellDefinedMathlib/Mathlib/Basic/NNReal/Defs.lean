module

public import Mathlib.Basic.NNReal.Defs
import all Mathlib.Basic.NNReal.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Well-definedness tags for `Mathlib.Basic.NNReal.Defs`

Mirror of `Mathlib.Basic.NNReal.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Basic.NNReal.Defs`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def NNReal : Type
--|   Nonnegative real numbers, denoted as `ℝ≥0` within the NNReal namespace
-- total

--| def NNReal.toReal : NNReal → ℝ
--|   Coercion `ℝ≥0 → ℝ`.
-- total

--| instance NNReal.instCoeReal : Coe NNReal ℝ

--| def NNReal.mk (x : ℝ) (hx : 0 ≤ x) : NNReal
--|   Constructor of ℝ≥0 from a nonnegative real number.
--|
--|   Important: You should use `NNReal.mk` instead of the anonymous constructor `⟨_, _⟩` to avoid
--|   abuse of the definitional equality between `ℝ≥0` and `{ r : ℝ // 0 ≤ r }`.
-- total

--| instance NNReal.instZero : Zero NNReal

--| instance NNReal.instOne : One NNReal

--| instance NNReal.instBot : Bot NNReal

--| instance NNReal.instSemilatticeSup : SemilatticeSup NNReal

--| instance NNReal.instOrderBot : OrderBot NNReal

--| instance NNReal.instAddCancelCommMonoid : AddCancelCommMonoid NNReal

--| instance NNReal.instSemilatticeInf : SemilatticeInf NNReal

--| instance NNReal.instCommMonoidWithZero : CommMonoidWithZero NNReal

--| instance NNReal.instDistribLattice : DistribLattice NNReal

--| instance NNReal.instPartialOrder : PartialOrder NNReal

--| instance NNReal.instSub : Sub NNReal

--| instance NNReal.instSemiring : Semiring NNReal

--| instance NNReal.instCommSemiring : CommSemiring NNReal

--| instance NNReal.instLinearOrder : LinearOrder NNReal

--| instance NNReal.instNNRatCast : NNRatCast NNReal

--| instance NNReal.instInv : Inv NNReal

--| instance NNReal.instDiv : Div NNReal

--| instance NNReal.instSMulNNRat : SMul ℚ≥0 NNReal

--| instance NNReal.zpow : Pow NNReal ℤ

--| instance NNReal.instSemifield : Semifield NNReal

--| instance NNReal.instLinearOrderedCommGroupWithZero : LinearOrderedCommGroupWithZero NNReal

--| def Real.toNNReal (r : ℝ) : NNReal
--|   Reinterpret a real number `r` as a non-negative real number. Returns `0` if `r < 0`.
-- Questionable: `toNNReal r = 0` for negative `r` is documented: a clamp, as
-- `ENNReal.ofReal`.
declare_well_defined (r : ℝ) : Real.toNNReal r if 0 ≤ r

--| def NNReal.toRealHom : NNReal →+* ℝ
--|   Coercion `ℝ≥0 → ℝ` as a `RingHom`.
--|
--|   TODO: what if we define `Coe ℝ≥0 ℝ` using this function?
-- total

--| instance NNReal.instSMulOfReal.{u_1} {M : Type u_1} [SMul ℝ M] : SMul NNReal M

--| instance NNReal.instMulActionOfReal.{u_1} {M : Type u_1} [MulAction ℝ M] : MulAction NNReal M

--| instance NNReal.instDistribMulActionOfReal.{u_1} {M : Type u_1} [AddMonoid M]
--|    [DistribMulAction ℝ M] : DistribMulAction NNReal M

--| instance NNReal.instModuleOfReal.{u_1} {M : Type u_1} [AddCommMonoid M] [Module ℝ M] :
--|    Module NNReal M

--| instance NNReal.instAlgebraOfReal.{u_1} {A : Type u_1} [Semiring A] [Algebra ℝ A] :
--|    Algebra NNReal A

--| def NNReal.gi : GaloisInsertion Real.toNNReal NNReal.toReal
--|   `Real.toNNReal` and `NNReal.toReal : ℝ≥0 → ℝ` form a Galois insertion.
-- total

--| def NNReal.orderIsoIccZeroCoe (a : NNReal) : ↑(Set.Icc 0 ↑a) ≃o ↑(Set.Iic a)
--|   If `a` is a nonnegative real number, then the closed interval `[0, a]` in `ℝ` is order
--|   isomorphic to the interval `Set.Iic a`.
-- total

--| instance NNReal.instConditionallyCompleteLinearOrderBot :
--|    ConditionallyCompleteLinearOrderBot NNReal

--| def Real.nnabs : ℝ →*₀ NNReal
--|   The absolute value on `ℝ` as a map to `ℝ≥0`.
-- total

/-! ## Tags of operations not declared in this module -/

-- `ℝ≥0` is a semifield, not a `DivisionRing`: `x / 0 = 0` and `0⁻¹ = 0` as in fields.
declare_well_defined (a b : NNReal) : a / b if b ≠ 0

declare_well_defined (a : NNReal) : a⁻¹ if a ≠ 0 by
  · exact_mod_cast h_wd

-- Questionable: truncated subtraction (`a - b = 0` for `a < b`) is documented, as for `ℕ`.
declare_well_defined (a b : NNReal) : a - b if b ≤ a
