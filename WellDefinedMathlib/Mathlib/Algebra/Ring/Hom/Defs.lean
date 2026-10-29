module

public import Mathlib.Algebra.Ring.Hom.Defs
import all Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Hom.Defs
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Ring.Hom.Defs`

Mirror of `Mathlib.Algebra.Ring.Hom.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Ring.Hom.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def NonUnitalRingHomClass.toNonUnitalRingHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2}
--|    {β : Type u_3} [NonUnitalNonAssocSemiring α] [NonUnitalNonAssocSemiring β]
--|    [FunLike F α β] [NonUnitalRingHomClass F α β] (f : F) : α →ₙ+* β
--|   Turn an element of a type `F` satisfying `NonUnitalRingHomClass F α β` into an actual
--|   `NonUnitalRingHom`. This is declared as the default coercion from `F` to `α →ₙ+* β`.
-- total

--| instance instCoeTCNonUnitalRingHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [NonUnitalNonAssocSemiring α] [NonUnitalNonAssocSemiring β] [FunLike F α β]
--|    [NonUnitalRingHomClass F α β] : CoeTC F (α →ₙ+* β)

--| instance NonUnitalRingHom.instFunLike.{u_2, u_3} {α : Type u_2} {β : Type u_3}
--|    [NonUnitalNonAssocSemiring α] [NonUnitalNonAssocSemiring β] : FunLike (α →ₙ+* β) α β

--| def NonUnitalRingHom.copy.{u_2, u_3} {α : Type u_2} {β : Type u_3}
--|    [NonUnitalNonAssocSemiring α] [NonUnitalNonAssocSemiring β] (f : α →ₙ+* β)
--|    (f' : α → β) (h : f' = ⇑f) : α →ₙ+* β
--|   Copy of a `RingHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def NonUnitalRingHom.id.{u_5} (α : Type u_5) [NonUnitalNonAssocSemiring α] : α →ₙ+* α
--|   The identity non-unital ring homomorphism from a non-unital semiring to itself.
-- total

--| instance NonUnitalRingHom.instZero.{u_2, u_3} {α : Type u_2} {β : Type u_3}
--|    [NonUnitalNonAssocSemiring α] [NonUnitalNonAssocSemiring β] : Zero (α →ₙ+* β)

--| def NonUnitalRingHom.comp.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} {γ : Type u_4}
--|    [NonUnitalNonAssocSemiring α] [NonUnitalNonAssocSemiring β]
--|    [NonUnitalNonAssocSemiring γ] (g : β →ₙ+* γ) (f : α →ₙ+* β) : α →ₙ+* γ
--|   Composition of non-unital ring homomorphisms is a non-unital ring homomorphism.
-- total

--| instance NonUnitalRingHom.instMonoidWithZero.{u_2} {α : Type u_2}
--|    [NonUnitalNonAssocSemiring α] : MonoidWithZero (α →ₙ+* α)

--| def RingHomClass.toRingHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [FunLike F α β] {x✝ : NonAssocSemiring α} {x✝¹ : NonAssocSemiring β}
--|    [RingHomClass F α β] (f : F) : α →+* β
--|   Turn an element of a type `F` satisfying `RingHomClass F α β` into an actual `RingHom`. This
--|   is declared as the default coercion from `F` to `α →+* β`.
-- total

--| instance instCoeTCRingHom.{u_1, u_2, u_3} {F : Type u_1} {α : Type u_2} {β : Type u_3}
--|    [FunLike F α β] {x✝ : NonAssocSemiring α} {x✝¹ : NonAssocSemiring β}
--|    [RingHomClass F α β] : CoeTC F (α →+* β)

--| instance RingHom.instFunLike.{u_2, u_3} {α : Type u_2} {β : Type u_3} {x✝ : NonAssocSemiring α}
--|    {x✝¹ : NonAssocSemiring β} : FunLike (α →+* β) α β

--| instance RingHom.instCoeMonoidWithZeroHom.{u_2, u_3} {α : Type u_2} {β : Type u_3}
--|    {x✝ : NonAssocSemiring α} {x✝¹ : NonAssocSemiring β} : Coe (α →+* β) (α →*₀ β)

--| instance RingHom.coeToMonoidHom.{u_2, u_3} {α : Type u_2} {β : Type u_3}
--|    {x✝ : NonAssocSemiring α} {x✝¹ : NonAssocSemiring β} : Coe (α →+* β) (α →* β)

--| def RingHom.copy.{u_2, u_3} {α : Type u_2} {β : Type u_3} {x✝ : NonAssocSemiring α}
--|    {x✝¹ : NonAssocSemiring β} (f : α →+* β) (f' : α → β) (h : f' = ⇑f) : α →+* β
--|   Copy of a `RingHom` with a new `toFun` equal to the old one. Useful to fix definitional
--|   equalities.
-- total

--| def RingHom.mk'.{u_2, u_3} {α : Type u_2} {β : Type u_3} [NonAssocSemiring α]
--|    [NonAssocRing β] (f : α →* β) (map_add : ∀ (a b : α), f (a + b) = f a + f b) :
--|    α →+* β
--|   Makes a ring homomorphism from a monoid homomorphism of rings which preserves addition.
-- total

--| def RingHom.id.{u_5} (α : Type u_5) [NonAssocSemiring α] : α →+* α
--|   The identity ring homomorphism from a semiring to itself.
-- total

--| def RingHom.comp.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} {γ : Type u_4}
--|    {x✝ : NonAssocSemiring α} {x✝¹ : NonAssocSemiring β} {x✝² : NonAssocSemiring γ}
--|    (g : β →+* γ) (f : α →+* β) : α →+* γ
--|   Composition of ring homomorphisms is a ring homomorphism.
-- total

--| instance RingHom.instOne.{u_2} {α : Type u_2} {x✝ : NonAssocSemiring α} : One (α →+* α)

--| instance RingHom.instMul.{u_2} {α : Type u_2} {x✝ : NonAssocSemiring α} : Mul (α →+* α)

--| instance RingHom.instMonoid.{u_2} {α : Type u_2} {x✝ : NonAssocSemiring α} : Monoid (α →+* α)

--| def AddMonoidHom.mkRingHomOfMulSelfOfTwoNeZero.{u_2, u_3} {α : Type u_2} {β : Type u_3}
--|    [CommRing α] [IsDomain α] [CommRing β] (f : β →+ α)
--|    (h : ∀ (x : β), f (x * x) = f x * f x) (h_two : 2 ≠ 0) (h_one : f 1 = 1) : β →+* α
--|   Make a ring homomorphism from an additive group homomorphism from a commutative ring to an
--|   integral domain that commutes with self multiplication, assumes that two is nonzero and `1` is
--|   sent to `1`.
-- total

/-! ## Tags of operations not declared in this module -/
