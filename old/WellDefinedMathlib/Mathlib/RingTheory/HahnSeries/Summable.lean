import Mathlib.RingTheory.HahnSeries.Summable
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.RingTheory.HahnSeries.Summable`

Mirror of `Mathlib.RingTheory.HahnSeries.Summable` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.HahnSeries.Summable`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| instance HahnSeries.SummableFamily.instFunLike.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R] :
--|    FunLike (HahnSeries.SummableFamily Γ R α) α (HahnSeries Γ R)

--| instance HahnSeries.SummableFamily.instAdd.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R] :
--|    Add (HahnSeries.SummableFamily Γ R α)

--| instance HahnSeries.SummableFamily.instZero.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R] :
--|    Zero (HahnSeries.SummableFamily Γ R α)

--| instance HahnSeries.SummableFamily.instSMul.{u_1, u_3, u_6, u_7} {Γ : Type u_1} {R : Type u_3}
--|    {β : Type u_6} [PartialOrder Γ] [AddCommMonoid R] {M : Type u_7}
--|    [SMulZeroClass M R] : SMul M (HahnSeries.SummableFamily Γ R β)

--| instance HahnSeries.SummableFamily.instAddCommMonoid.{u_1, u_3, u_5} {Γ : Type u_1}
--|    {R : Type u_3} {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R] :
--|    AddCommMonoid (HahnSeries.SummableFamily Γ R α)

--| def HahnSeries.SummableFamily.coeff.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R]
--|    (s : HahnSeries.SummableFamily Γ R α) (g : Γ) : α →₀ R
--|   The coefficient function of a summable family, as a finsupp on the parameter type.
-- total

--| def HahnSeries.SummableFamily.hsum.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R]
--|    (s : HahnSeries.SummableFamily Γ R α) : HahnSeries Γ R
--|   The infinite sum of a `SummableFamily` of Hahn series.
-- total

--| def HahnSeries.SummableFamily.single.{u_1, u_3, u_7} {Γ : Type u_1} {R : Type u_3}
--|    [PartialOrder Γ] [AddCommMonoid R] {ι : Type u_7} [DecidableEq ι] (i : ι)
--|    (x : HahnSeries Γ R) : HahnSeries.SummableFamily Γ R ι
--|   The summable family made of a single Hahn series.
-- total

--| def HahnSeries.SummableFamily.const.{u_1, u_3, u_7} {Γ : Type u_1} {R : Type u_3}
--|    [PartialOrder Γ] [AddCommMonoid R] (ι : Type u_7) [Finite ι] (x : HahnSeries Γ R) :
--|    HahnSeries.SummableFamily Γ R ι
--|   The summable family made of a constant Hahn series.
-- total

--| def HahnSeries.SummableFamily.Equiv.{u_1, u_3, u_5, u_6} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} {β : Type u_6} [PartialOrder Γ] [AddCommMonoid R] (e : α ≃ β)
--|    (s : HahnSeries.SummableFamily Γ R α) : HahnSeries.SummableFamily Γ R β
--|   A summable family induced by an equivalence of the parametrizing type.
-- total

--| def HahnSeries.SummableFamily.smulFamily.{u_1, u_3, u_4, u_5} {Γ : Type u_1}
--|    {R : Type u_3} {V : Type u_4} {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R]
--|    [AddCommMonoid V] [SMulWithZero R V] (f : α → R)
--|    (s : HahnSeries.SummableFamily Γ V α) : HahnSeries.SummableFamily Γ V α
--|   The summable family given by multiplying every series in a summable family by a scalar.
-- total

--| instance HahnSeries.SummableFamily.instNeg.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommGroup R] :
--|    Neg (HahnSeries.SummableFamily Γ R α)

--| instance HahnSeries.SummableFamily.instSub.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommGroup R] :
--|    Sub (HahnSeries.SummableFamily Γ R α)

--| instance HahnSeries.SummableFamily.instAddCommGroup.{u_1, u_3, u_5} {Γ : Type u_1}
--|    {R : Type u_3} {α : Type u_5} [PartialOrder Γ] [AddCommGroup R] :
--|    AddCommGroup (HahnSeries.SummableFamily Γ R α)

--| def HahnSeries.SummableFamily.smul.{u_1, u_2, u_3, u_4, u_5, u_6} {Γ : Type u_1}
--|    {Γ' : Type u_2} {R : Type u_3} {V : Type u_4} {α : Type u_5} {β : Type u_6}
--|    [PartialOrder Γ] [PartialOrder Γ'] [AddCommMonoid V] [AddCommMonoid R]
--|    [SMulWithZero R V] [VAdd Γ Γ'] [IsOrderedCancelVAdd Γ Γ']
--|    (s : HahnSeries.SummableFamily Γ R α) (t : HahnSeries.SummableFamily Γ' V β) :
--|    HahnSeries.SummableFamily Γ' V (α × β)
--|   An elementwise scalar multiplication of one summable family on another.
-- total

--| instance HahnSeries.SummableFamily.instSMul_1.{u_1, u_2, u_3, u_4, u_6} {Γ : Type u_1}
--|    {Γ' : Type u_2} {R : Type u_3} {V : Type u_4} {β : Type u_6} [PartialOrder Γ]
--|    [PartialOrder Γ'] [AddCommMonoid V] [AddCommMonoid R] [SMulWithZero R V] [VAdd Γ Γ']
--|    [IsOrderedCancelVAdd Γ Γ'] :
--|    SMul (HahnSeries Γ R) (HahnSeries.SummableFamily Γ' V β)

--| instance HahnSeries.SummableFamily.instModule.{u_1, u_2, u_3, u_4, u_5} {Γ : Type u_1}
--|    {Γ' : Type u_2} {R : Type u_3} {V : Type u_4} {α : Type u_5} [AddCommMonoid Γ]
--|    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] [PartialOrder Γ'] [AddAction Γ Γ']
--|    [IsOrderedCancelVAdd Γ Γ'] [Semiring R] [AddCommMonoid V] [Module R V] :
--|    Module (HahnSeries Γ R) (HahnSeries.SummableFamily Γ' V α)

--| def HahnSeries.SummableFamily.lsum.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
--|    [Semiring R] : HahnSeries.SummableFamily Γ R α →ₗ[HahnSeries Γ R] HahnSeries Γ R
--|   The summation of a `summable_family` as a `LinearMap`.
-- total

--| def HahnSeries.SummableFamily.mul.{u_1, u_3, u_5, u_6} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} {β : Type u_6} [AddCommMonoid Γ] [PartialOrder Γ]
--|    [IsOrderedCancelAddMonoid Γ] [Semiring R] (s : HahnSeries.SummableFamily Γ R α)
--|    (t : HahnSeries.SummableFamily Γ R β) : HahnSeries.SummableFamily Γ R (α × β)
--|   A summable family given by pointwise multiplication of a pair of summable families.
-- total

--| def HahnSeries.SummableFamily.ofFinsupp.{u_1, u_3, u_5} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} [PartialOrder Γ] [AddCommMonoid R] (f : α →₀ HahnSeries Γ R) :
--|    HahnSeries.SummableFamily Γ R α
--|   A family with only finitely many nonzero elements is summable.
-- total

--| def HahnSeries.SummableFamily.embDomain.{u_1, u_3, u_5, u_6} {Γ : Type u_1} {R : Type u_3}
--|    {α : Type u_5} {β : Type u_6} [PartialOrder Γ] [AddCommMonoid R]
--|    (s : HahnSeries.SummableFamily Γ R α) (f : α ↪ β) : HahnSeries.SummableFamily Γ R β
--|   A summable family can be reindexed by an embedding without changing its sum.
-- total

--| def HahnSeries.SummableFamily.powers.{u_1, u_3} {Γ : Type u_1} {R : Type u_3}
--|    [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]
--|    (x : HahnSeries Γ R) : HahnSeries.SummableFamily Γ R ℕ
--|   A summable family of powers of a Hahn series `x`. If `x` has non-positive `orderTop`, then
--|   return a junk value given by pretending `x = 0`.
declare_well_defined {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] (x : HahnSeries Γ R) :
    HahnSeries.SummableFamily.powers x if 0 < x.orderTop

--| def HahnSeries.toOrderTopSubOnePos.{u_1, u_3} {Γ : Type u_1} {R : Type u_3}
--|    [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]
--|    {x : HahnSeries Γ R} (h : 0 < (x - 1).orderTop) :
--|    ↥(HahnSeries.orderTopSubOnePos Γ R)
--|   Make an element of `orderTopSubOnePos`
-- total

--| instance HahnSeries.instDivInvMonoid.{u_1, u_3} {Γ : Type u_1} {R : Type u_3} [AddCommGroup Γ]
--|    [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field R] : DivInvMonoid (HahnSeries Γ R)

--| instance HahnSeries.instField.{u_1, u_3} {Γ : Type u_1} {R : Type u_3} [AddCommGroup Γ]
--|    [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field R] : Field (HahnSeries Γ R)

/-! ## Tags of operations not declared in this module -/
