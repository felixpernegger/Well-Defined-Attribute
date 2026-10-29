module

public import Mathlib.Algebra.Order.Archimedean.Class
import all Mathlib.Algebra.Order.Archimedean.Class
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.Lattice
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Archimedean.Class`

Mirror of `Mathlib.Algebra.Order.Archimedean.Class` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Order.Archimedean.Class`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MulArchimedeanOrder.{u_1} (M : Type u_1) : Type u_1
--|   Type synonym to equip an ordered group with a new `Preorder` defined by the infinitesimal
--|   order of elements. `a` is said less than `b` if `b` is infinitesimal comparing to `a`, or more
--|   precisely, `∀ n, |b|ₘ ^ n < |a|ₘ`. If `a` and `b` are neither infinitesimal to each other,
--|   they are equivalent in this order.
-- total

--| def ArchimedeanOrder.{u_1} (M : Type u_1) : Type u_1
--|   Type synonym to equip an ordered group with a new `Preorder` defined by the infinitesimal
--|   order of elements. `a` is said less than `b` if `b` is infinitesimal comparing to `a`, or more
--|   precisely, `∀ n, n • |b| < |a|`. If `a` and `b` are neither infinitesimal to each other, they
--|   are equivalent in this order.
-- total

--| def MulArchimedeanOrder.of.{u_1} {M : Type u_1} : M ≃ MulArchimedeanOrder M
--|   Create a `MulArchimedeanOrder` element from the underlying type.
-- total

--| def ArchimedeanOrder.of.{u_1} {M : Type u_1} : M ≃ ArchimedeanOrder M
--|   Create a `ArchimedeanOrder` element from the underlying type.
-- total

--| def MulArchimedeanOrder.val.{u_1} {M : Type u_1} : MulArchimedeanOrder M ≃ M
--|   Retrieve the underlying value from a `MulArchimedeanOrder` element.
-- total

--| def ArchimedeanOrder.val.{u_1} {M : Type u_1} : ArchimedeanOrder M ≃ M
--|   Retrieve the underlying value from a `ArchimedeanOrder` element.
-- total

--| instance MulArchimedeanOrder.instLE.{u_1} {M : Type u_1} [Group M] [Lattice M] :
--|    LE (MulArchimedeanOrder M)

--| instance ArchimedeanOrder.instLE.{u_1} {M : Type u_1} [AddGroup M] [Lattice M] :
--|    LE (ArchimedeanOrder M)

--| instance MulArchimedeanOrder.instLT.{u_1} {M : Type u_1} [Group M] [Lattice M] :
--|    LT (MulArchimedeanOrder M)

--| instance ArchimedeanOrder.instLT.{u_1} {M : Type u_1} [AddGroup M] [Lattice M] :
--|    LT (ArchimedeanOrder M)

--| instance ArchimedeanOrder.instPreorder.{u_2} {M : Type u_2} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] : Preorder (ArchimedeanOrder M)

--| instance MulArchimedeanOrder.instPreorder.{u_2} {M : Type u_2} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] : Preorder (MulArchimedeanOrder M)

--| def MulArchimedeanOrder.orderHom.{u_2, u_3} {M : Type u_2} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] {N : Type u_3} [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
--|    (f : M →*o N) : MulArchimedeanOrder M →o MulArchimedeanOrder N
--|   An `OrderMonoidHom` can be made to an `OrderHom` between their `MulArchimedeanOrder`.
-- total

--| def ArchimedeanOrder.orderHom.{u_2, u_3} {M : Type u_2} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] {N : Type u_3} [AddCommGroup N] [LinearOrder N]
--|    [IsOrderedAddMonoid N] (f : M →+o N) : ArchimedeanOrder M →o ArchimedeanOrder N
--|   An `OrderAddMonoidHom` can be made to an `OrderHom` between their `ArchimedeanOrder`.
-- total

--| def MulArchimedeanClass.{u_1} (M : Type u_1) [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] : Type u_1
--|   `MulArchimedeanClass M` is the quotient of the group `M` by multiplicative archimedean
--|   equivalence, where two elements `a` and `b` are in the same class iff `(∃ m : ℕ, |b|ₘ ≤ |a|ₘ ^
--|   m) ∧ (∃ n : ℕ, |a|ₘ ≤ |b|ₘ ^ n)`.
-- total

--| def ArchimedeanClass.{u_1} (M : Type u_1) [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] : Type u_1
--|   `ArchimedeanClass M` is the quotient of the additive group `M` by additive archimedean
--|   equivalence, where two elements `a` and `b` are in the same class iff `(∃ m : ℕ, |b| ≤ m •
--|   |a|) ∧ (∃ n : ℕ, |a| ≤ n • |b|)`.
-- total

--| def MulArchimedeanClass.mk.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (a : M) : MulArchimedeanClass M
--|   The archimedean class of a given element.
-- total

--| def ArchimedeanClass.mk.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (a : M) : ArchimedeanClass M
--|   The archimedean class of a given element.
-- total

--| def MulArchimedeanClass.lift.{u_1, u_2} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] {α : Type u_2} (f : M → α)
--|    (h : ∀ (a b : M), MulArchimedeanClass.mk a = MulArchimedeanClass.mk b → f a = f b) :
--|    MulArchimedeanClass M → α
--|   Lift a `M → α` function to `MulArchimedeanClass M → α`.
-- total

--| def ArchimedeanClass.lift.{u_1, u_2} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] {α : Type u_2} (f : M → α)
--|    (h : ∀ (a b : M), ArchimedeanClass.mk a = ArchimedeanClass.mk b → f a = f b) :
--|    ArchimedeanClass M → α
--|   Lift a `M → α` function to `ArchimedeanClass M → α`.
-- total

--| def MulArchimedeanClass.lift₂.{u_1, u_2} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] {α : Type u_2} (f : M → M → α)
--|    (h :
--|      ∀ (a₁ b₁ a₂ b₂ : M),
--|        MulArchimedeanClass.mk a₁ = MulArchimedeanClass.mk b₁ →
--|          MulArchimedeanClass.mk a₂ = MulArchimedeanClass.mk b₂ → f a₁ a₂ = f b₁ b₂) :
--|    MulArchimedeanClass M → MulArchimedeanClass M → α
--|   Lift a `M → M → α` function to `MulArchimedeanClass M → MulArchimedeanClass M → α`.
-- total

--| def ArchimedeanClass.lift₂.{u_1, u_2} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] {α : Type u_2} (f : M → M → α)
--|    (h :
--|      ∀ (a₁ b₁ a₂ b₂ : M),
--|        ArchimedeanClass.mk a₁ = ArchimedeanClass.mk b₁ →
--|          ArchimedeanClass.mk a₂ = ArchimedeanClass.mk b₂ → f a₁ a₂ = f b₁ b₂) :
--|    ArchimedeanClass M → ArchimedeanClass M → α
--|   Lift a `M → M → α` function to `ArchimedeanClass M → ArchimedeanClass M → α`.
-- total

--| def MulArchimedeanClass.out.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (A : MulArchimedeanClass M) : M
--|   Choose a representative element from a given archimedean class.
-- A chosen representative, as documented.
-- total

--| def ArchimedeanClass.out.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (A : ArchimedeanClass M) : M
--|   Choose a representative element from a given archimedean class.
-- A chosen representative, as documented.
-- total

--| instance MulArchimedeanClass.instLinearOrder.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] : LinearOrder (MulArchimedeanClass M)

--| instance ArchimedeanClass.instLinearOrder.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] : LinearOrder (ArchimedeanClass M)

--| instance MulArchimedeanClass.instOrderTop.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] : OrderTop (MulArchimedeanClass M)

--| instance ArchimedeanClass.instOrderTop.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] : OrderTop (ArchimedeanClass M)

--| def MulArchimedeanClass.orderHom.{u_1, u_2} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] {N : Type u_2} [CommGroup N] [LinearOrder N] [IsOrderedMonoid N]
--|    (f : M →*o N) : MulArchimedeanClass M →o MulArchimedeanClass N
--|   An `OrderMonoidHom` can be lifted to an `OrderHom` over archimedean classes.
-- total

--| def ArchimedeanClass.orderHom.{u_1, u_2} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] {N : Type u_2} [AddCommGroup N] [LinearOrder N]
--|    [IsOrderedAddMonoid N] (f : M →+o N) : ArchimedeanClass M →o ArchimedeanClass N
--|   An `OrderAddMonoidHom` can be lifted to an `OrderHom` over archimedean classes.
-- total

--| def MulArchimedeanClass.liftOrderHom.{u_1, u_2} {M : Type u_1} [CommGroup M]
--|    [LinearOrder M] [IsOrderedMonoid M] {α : Type u_2} [PartialOrder α] (f : M → α)
--|    (h : ∀ (a b : M), MulArchimedeanClass.mk a ≤ MulArchimedeanClass.mk b → f a ≤ f b) :
--|    MulArchimedeanClass M →o α
--|   Lift a function `M → α` that's monotone along archimedean classes to a monotone function
--|   `MulArchimedeanClass M →o α`.
-- total

--| def ArchimedeanClass.liftOrderHom.{u_1, u_2} {M : Type u_1} [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] {α : Type u_2} [PartialOrder α] (f : M → α)
--|    (h : ∀ (a b : M), ArchimedeanClass.mk a ≤ ArchimedeanClass.mk b → f a ≤ f b) :
--|    ArchimedeanClass M →o α
--|   Lift a function `M → α` that's monotone along archimedean classes to a monotone function
--|   `ArchimedeanClass M →o α`.
-- total

--| def MulArchimedeanClass.subsemigroup.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (s : UpperSet (MulArchimedeanClass M)) : Subsemigroup M
--|   Given a `UpperSet` of `MulArchimedeanClass`, all group elements belonging to these classes
--|   form a subsemigroup. This is not yet a subgroup because it doesn't contain the identity if `s
--|   = ⊤`.
-- `∅` for `s = ⊤` is honest (documented).
-- total

--| def ArchimedeanClass.subsemigroup.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (s : UpperSet (ArchimedeanClass M)) : AddSubsemigroup M
--|   Given a `UpperSet` of `ArchimedeanClass`, all group elements belonging to these classes form a
--|   subsemigroup. This is not yet a subgroup because it doesn't contain the identity if `s = ⊤`.
-- `∅` for `s = ⊤` is honest (documented).
-- total

--| def MulArchimedeanClass.subgroup.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (s : UpperSet (MulArchimedeanClass M)) : Subgroup M
--|   Make `MulArchimedeanClass.subsemigroup` a subgroup by assigning s = ⊤ with a junk value ⊥.
declare_well_defined {M : Type*} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    (s : UpperSet (MulArchimedeanClass M)) :
    MulArchimedeanClass.subgroup s if s ≠ ⊤

--| def ArchimedeanClass.addSubgroup.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (s : UpperSet (ArchimedeanClass M)) : AddSubgroup M
--|   Make `ArchimedeanClass.subsemigroup` a subgroup by assigning s = ⊤ with a junk value ⊥.
declare_well_defined {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    (s : UpperSet (ArchimedeanClass M)) :
    ArchimedeanClass.addSubgroup s if s ≠ ⊤

--| abbrev MulArchimedeanClass.ballSubgroup.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (c : MulArchimedeanClass M) : Subgroup M
--|   An open ball defined by `MulArchimedeanClass.subgroup` of `UpperSet.Ioi c`. For `c = ⊤`, we
--|   assign the junk value `⊥`.
-- `ballSubgroup` is an `abbrev` for `subgroup (UpperSet.Ioi c)`.
declare_well_defined {M : Type*} [CommGroup M] [LinearOrder M] [IsOrderedMonoid M]
    (c : MulArchimedeanClass M) :
    MulArchimedeanClass.ballSubgroup c if c ≠ ⊤ by
  · intro h
    apply h_wd
    by_contra hc
    have : (⊤ : MulArchimedeanClass M) ∈ (UpperSet.Ioi c : Set _) := lt_top_iff_ne_top.2 hc
    rw [h, UpperSet.coe_top] at this
    exact this

--| abbrev ArchimedeanClass.ballAddSubgroup.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (c : ArchimedeanClass M) : AddSubgroup M
--|   An open ball defined by `ArchimedeanClass.addSubgroup` of `UpperSet.Ioi c`. For `c = ⊤`, we
--|   assign the junk value `⊥`.
-- `ballAddSubgroup` is an `abbrev` for `addSubgroup (UpperSet.Ioi c)`.
declare_well_defined {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    (c : ArchimedeanClass M) :
    ArchimedeanClass.ballAddSubgroup c if c ≠ ⊤ by
  · intro h
    apply h_wd
    by_contra hc
    have : (⊤ : ArchimedeanClass M) ∈ (UpperSet.Ioi c : Set _) := lt_top_iff_ne_top.2 hc
    rw [h, UpperSet.coe_top] at this
    exact this

--| abbrev MulArchimedeanClass.closedBallSubgroup.{u_1} {M : Type u_1} [CommGroup M]
--|    [LinearOrder M] [IsOrderedMonoid M] (c : MulArchimedeanClass M) : Subgroup M
--|   A closed ball defined by `MulArchimedeanClass.subgroup` of `UpperSet.Ici c`.
-- `UpperSet.Ici c ≠ ⊤` (it contains `c`), so the junk of `subgroup` never occurs.
-- total

--| abbrev ArchimedeanClass.closedBallAddSubgroup.{u_1} {M : Type u_1} [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] (c : ArchimedeanClass M) : AddSubgroup M
--|   A closed ball defined by `ArchimedeanClass.addSubgroup` of `UpperSet.Ici c`.
-- `UpperSet.Ici c ≠ ⊤` (it contains `c`), so the junk of `addSubgroup` never occurs.
-- total

--| abbrev FiniteMulArchimedeanClass.{u_1} (M : Type u_1) [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] : Type u_1
--|   `FiniteMulArchimedeanClass M` is the quotient of the non-one elements of the group `M` by
--|   multiplicative archimedean equivalence, where two elements `a` and `b` are in the same class
--|   iff `(∃ m : ℕ, |b|ₘ ≤ |a|ₘ ^ m) ∧ (∃ n : ℕ, |a|ₘ ≤ |b|ₘ ^ n)`.
--|
--|   It is defined as the subtype of non-top elements of `MulArchimedeanClass M` (`⊤ :
--|   MulArchimedeanClass M` is the archimedean class of `1`).
--|
--|   This is useful since the family of non-top archimedean classes is linearly independent.
-- total

--| abbrev FiniteArchimedeanClass.{u_1} (M : Type u_1) [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] : Type u_1
--|   `FiniteArchimedeanClass M` is the quotient of the non-zero elements of the additive group `M`
--|   by additive archimedean equivalence, where two elements `a` and `b` are in the same class iff
--|   `(∃ m : ℕ, |b| ≤ m • |a|) ∧ (∃ n : ℕ, |a| ≤ n • |b|)`.
--|
--|   It is defined as the subtype of non-top elements of `ArchimedeanClass M` (`⊤ :
--|   ArchimedeanClass M` is the archimedean class of `0`).
--|
--|   This is useful since the family of non-top archimedean classes is linearly independent.
-- total

--| def FiniteMulArchimedeanClass.mk.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (a : M) (h : a ≠ 1) : FiniteMulArchimedeanClass M
--|   Create a `FiniteMulArchimedeanClass` from a non-one element.
-- total

--| def FiniteArchimedeanClass.mk.{u_1} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] (a : M) (h : a ≠ 0) : FiniteArchimedeanClass M
--|   Create a `FiniteArchimedeanClass` from a non-zero element.
-- total

--| def FiniteMulArchimedeanClass.lift.{u_1, u_2} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] {α : Type u_2} (f : { a // a ≠ 1 } → α)
--|    (h :
--|      ∀ (a b : { a // a ≠ 1 }),
--|        FiniteMulArchimedeanClass.mk ↑a ⋯ = FiniteMulArchimedeanClass.mk ↑b ⋯ →
--|          f a = f b) :
--|    FiniteMulArchimedeanClass M → α
--|   Lift a `f : {a : M // a ≠ 1} → α` function to `FiniteMulArchimedeanClass M → α`.
-- total

--| def FiniteArchimedeanClass.lift.{u_1, u_2} {M : Type u_1} [AddCommGroup M] [LinearOrder M]
--|    [IsOrderedAddMonoid M] {α : Type u_2} (f : { a // a ≠ 0 } → α)
--|    (h :
--|      ∀ (a b : { a // a ≠ 0 }),
--|        FiniteArchimedeanClass.mk ↑a ⋯ = FiniteArchimedeanClass.mk ↑b ⋯ → f a = f b) :
--|    FiniteArchimedeanClass M → α
--|   Lift a `f : {a : M // a ≠ 0} → α` function to `FiniteArchimedeanClass M → α`.
-- total

--| def FiniteMulArchimedeanClass.liftOrderHom.{u_1, u_2} {M : Type u_1} [CommGroup M]
--|    [LinearOrder M] [IsOrderedMonoid M] {α : Type u_2} [PartialOrder α]
--|    (f : { a // a ≠ 1 } → α)
--|    (h :
--|      ∀ (a b : { a // a ≠ 1 }),
--|        FiniteMulArchimedeanClass.mk ↑a ⋯ ≤ FiniteMulArchimedeanClass.mk ↑b ⋯ →
--|          f a ≤ f b) :
--|    FiniteMulArchimedeanClass M →o α
--|   Lift a function `{a : M // a ≠ 1} → α` that's monotone along archimedean classes to a monotone
--|   function `FiniteMulArchimedeanClass M →o α`.
-- total

--| def FiniteArchimedeanClass.liftOrderHom.{u_1, u_2} {M : Type u_1} [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] {α : Type u_2} [PartialOrder α]
--|    (f : { a // a ≠ 0 } → α)
--|    (h :
--|      ∀ (a b : { a // a ≠ 0 }),
--|        FiniteArchimedeanClass.mk ↑a ⋯ ≤ FiniteArchimedeanClass.mk ↑b ⋯ → f a ≤ f b) :
--|    FiniteArchimedeanClass M →o α
--|   Lift a function `{a : M // a ≠ 1} → α` that's monotone along archimedean classes to a monotone
--|   function `FiniteArchimedeanClass M₁ →o α`.
-- total

--| def FiniteMulArchimedeanClass.withTopOrderIso.{u_1} (M : Type u_1) [CommGroup M]
--|    [LinearOrder M] [IsOrderedMonoid M] :
--|    WithTop (FiniteMulArchimedeanClass M) ≃o MulArchimedeanClass M
--|   Adding top to the type of finite classes yields the type of all classes.
-- total

--| def FiniteArchimedeanClass.withTopOrderIso.{u_1} (M : Type u_1) [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] :
--|    WithTop (FiniteArchimedeanClass M) ≃o ArchimedeanClass M
--|   Adding top to the type of finite classes yields the type of all classes.
-- total

--| def FiniteMulArchimedeanClass.congrOrderIso.{u_1, u_2} {M : Type u_1} [CommGroup M]
--|    [LinearOrder M] [IsOrderedMonoid M] {N : Type u_2} [CommGroup N] [LinearOrder N]
--|    [IsOrderedMonoid N] (e : MulArchimedeanClass M ≃o MulArchimedeanClass N) :
--|    FiniteMulArchimedeanClass M ≃o FiniteMulArchimedeanClass N
--|   An `OrderIso` on `MulArchimedeanClass` induces an `OrderIso` on `FiniteMulArchimedeanClass`.
-- total

--| def FiniteArchimedeanClass.congrOrderIso.{u_1, u_2} {M : Type u_1} [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] {N : Type u_2} [AddCommGroup N]
--|    [LinearOrder N] [IsOrderedAddMonoid N]
--|    (e : ArchimedeanClass M ≃o ArchimedeanClass N) :
--|    FiniteArchimedeanClass M ≃o FiniteArchimedeanClass N
--|   An `OrderIso` on `ArchimedeanClass` induces an `OrderIso` on `FiniteArchimedeanClass`.
-- total

--| def FiniteMulArchimedeanClass.toUpperSetMulArchimedeanClass.{u_1} {M : Type u_1}
--|    [CommGroup M] [LinearOrder M] [IsOrderedMonoid M] :
--|    UpperSet (FiniteMulArchimedeanClass M) ↪o UpperSet (MulArchimedeanClass M)
--|   The upper set in `MulArchimedeanClass M` consisting of an upper set in
--|   `FiniteMulArchimedeanClass M` plus `⊤`.
-- total

--| def FiniteArchimedeanClass.toUpperSetAddArchimedeanClass.{u_1} {M : Type u_1}
--|    [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] :
--|    UpperSet (FiniteArchimedeanClass M) ↪o UpperSet (ArchimedeanClass M)
--|   The upper set in `ArchimedeanClass M` consisting of an upper set in `FiniteArchimedeanClass M`
--|   plus `⊤`.
-- total

--| def FiniteMulArchimedeanClass.subgroup.{u_1} {M : Type u_1} [CommGroup M] [LinearOrder M]
--|    [IsOrderedMonoid M] (s : UpperSet (FiniteMulArchimedeanClass M)) : Subgroup M
--|   The `MulArchimedeanClass.subsemigroup` associated to an upper set in
--|   `FiniteMulArchimedeanClass M` is a subgroup.
-- `⊥` for the empty upper set is honest (only `1` lies in class `⊤`).
-- total

--| def FiniteArchimedeanClass.addSubgroup.{u_1} {M : Type u_1} [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] (s : UpperSet (FiniteArchimedeanClass M)) :
--|    AddSubgroup M
--|   The `ArchimedeanClass.subsemigroup` associated to an upper set in `FiniteArchimedeanClass M`
--|   is a subgroup.
-- `⊥` for the empty upper set is honest (only `0` lies in class `⊤`).
-- total

--| abbrev FiniteMulArchimedeanClass.ballSubgroup.{u_1} {M : Type u_1} [CommGroup M]
--|    [LinearOrder M] [IsOrderedMonoid M] (c : FiniteMulArchimedeanClass M) : Subgroup M
--|   An open ball defined by `FiniteMulArchimedeanClass.subgroup` of `UpperSet.Ioi c`.
-- total

--| abbrev FiniteArchimedeanClass.ballAddSubgroup.{u_1} {M : Type u_1} [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] (c : FiniteArchimedeanClass M) :
--|    AddSubgroup M
--|   An open ball defined by `FiniteArchimedeanClass.addSubgroup` of `UpperSet.Ioi c`.
-- total

--| abbrev FiniteMulArchimedeanClass.closedBallSubgroup.{u_1} {M : Type u_1} [CommGroup M]
--|    [LinearOrder M] [IsOrderedMonoid M] (c : FiniteMulArchimedeanClass M) : Subgroup M
--|   A closed ball defined by `FiniteMulArchimedeanClass.subgroup` of `UpperSet.Ici c`.
-- total

--| abbrev FiniteArchimedeanClass.closedBallAddSubgroup.{u_1} {M : Type u_1} [AddCommGroup M]
--|    [LinearOrder M] [IsOrderedAddMonoid M] (c : FiniteArchimedeanClass M) :
--|    AddSubgroup M
--|   A closed ball defined by `FiniteArchimedeanClass.addSubgroup` of `UpperSet.Ici c`.
-- total

/-! ## Tags of operations not declared in this module -/
