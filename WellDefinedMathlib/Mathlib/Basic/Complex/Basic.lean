module

public import Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Complex.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Prod
public import WellDefinedMathlib.Mathlib.Algebra.Ring.CharZero
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.SetNotation

/-!
# Well-definedness tags for `Mathlib.Basic.Complex.Basic`

Mirror of `Mathlib.Basic.Complex.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Basic.Complex.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Complex.equivRealProd : ℂ ≃ ℝ × ℝ
--|   The equivalence between the complex numbers and `ℝ × ℝ`.
-- total

--| def Complex.ofReal (r : ℝ) : ℂ
--|   The natural inclusion of the real numbers into the complex numbers.
-- total

--| instance Complex.instCoeReal : Coe ℝ ℂ

--| def Complex.reProdIm (s t : Set ℝ) : Set ℂ
--|   The product of a set on the real axis and a set on the imaginary axis of the complex plane,
--|   denoted by `s ×ℂ t`.
-- total

--| instance Complex.instZero : Zero ℂ

--| instance Complex.instOne : One ℂ

--| instance Complex.instAdd : Add ℂ

--| instance Complex.instNeg : Neg ℂ

--| instance Complex.instSub : Sub ℂ

--| def Complex.mulAux.{u_1} {R : Type u_1} [SMul R ℝ] (re : R) (im : ℝ) (z : ℂ) : ℂ
--|   `mulAux` is an auxiliary definition for defining multiplication and scalar multiplication on
--|   `ℂ` in such a way that `real_smul {x : ℝ} {z : ℂ} : x • z = x * z` holds definitionally. This
--|   makes sure that `Module.restrictScalars ℝ ℂ ℂ = Complex.instModule` definitionally.
-- total

--| instance Complex.instMul : Mul ℂ

--| def Complex.I : ℂ
--|   The imaginary unit.
-- total

--| def Complex.equivRealProdAddHom : ℂ ≃+ ℝ × ℝ
--|   The natural `AddEquiv` from `ℂ` to `ℝ × ℝ`.
-- total

--| def Complex.SMul.instSMulRealComplex.{u_1} {R : Type u_1} [SMul R ℝ] : SMul R ℂ
--|   Scalar multiplication by `R` on `ℝ` extends to `ℂ`. This is used here and in
--|   `Mathlib/LinearAlgebra/Complex/Module.lean` to transfer instances from `ℝ` to `ℂ`, but is not
--|   needed outside, so we make it scoped.
-- total

--| instance Complex.addCommGroup : AddCommGroup ℂ

--| instance Complex.instNatCast : NatCast ℂ

--| instance Complex.instIntCast : IntCast ℂ

--| instance Complex.instNNRatCast : NNRatCast ℂ

--| instance Complex.instRatCast : RatCast ℂ

--| instance Complex.addGroupWithOne : AddGroupWithOne ℂ

--| instance Complex.commRing : CommRing ℂ

--| instance Complex.instRing : Ring ℂ

--| instance Complex.instNonUnitalCommRing : NonUnitalCommRing ℂ

--| instance Complex.instCommSemiring : CommSemiring ℂ

--| instance Complex.instSemiring : Semiring ℂ

--| instance Complex.instAddCommMonoid : AddCommMonoid ℂ

--| def Complex.reAddGroupHom : ℂ →+ ℝ
--|   The "real part" map, considered as an additive group homomorphism.
-- total

--| def Complex.imAddGroupHom : ℂ →+ ℝ
--|   The "imaginary part" map, considered as an additive group homomorphism.
-- total

--| instance Complex.instStarRing : StarRing ℂ

--| def Complex.normSq : ℂ →*₀ ℝ
--|   The norm squared function.
-- total

--| def Complex.ofRealHom : ℝ →+* ℂ
--|   The coercion `ℝ → ℂ` as a `RingHom`.
-- total

--| instance Complex.instInv : Inv ℂ

--| instance Complex.instDivInvMonoid : DivInvMonoid ℂ

--| instance Complex.instField : Field ℂ

--| def Complex.Rectangle (z w : ℂ) : Set ℂ
--|   A `Rectangle` is an axis-parallel rectangle with corners `z` and `w`.
-- total

/-! ## Tags of operations not declared in this module -/
