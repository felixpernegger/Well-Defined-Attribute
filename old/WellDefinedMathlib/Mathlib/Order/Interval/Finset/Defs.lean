import Mathlib.Order.Interval.Finset.Defs
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
import WellDefinedMathlib.Mathlib.Data.Fintype.Card
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Basic

/-!
# Well-definedness tags for `Mathlib.Order.Interval.Finset.Defs`

Mirror of `Mathlib.Order.Interval.Finset.Defs` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Order.Interval.Finset.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev LocallyFiniteOrder.mk'.{u_1} {α : Type u_1} [Preorder α]
--|    (finsetIcc finsetIco finsetIoc finsetIoo : α → α → Finset α)
--|    (finset_mem_Icc : ∀ (a b x : α), x ∈ finsetIcc a b ↔ x ≤ a ∧ b ≤ x)
--|    (finset_mem_Ico : ∀ (a b x : α), x ∈ finsetIco a b ↔ x ≤ a ∧ b < x)
--|    (finset_mem_Ioc : ∀ (a b x : α), x ∈ finsetIoc a b ↔ x < a ∧ b ≤ x)
--|    (finset_mem_Ioo : ∀ (a b x : α), x ∈ finsetIoo a b ↔ x < a ∧ b < x) :
--|    LocallyFiniteOrder α
--|   `LocallyFiniteOrder.mk'` is the dual of `LocallyFiniteOrder.mk`, which we need for `to_dual`.
--|   Please avoid using this directly.
-- total

--| def LocallyFiniteOrder.ofIcc'.{u_1} (α : Type u_1) [Preorder α] [DecidableLE α]
--|    (finsetIcc : α → α → Finset α)
--|    (mem_Icc : ∀ (a b x : α), x ∈ finsetIcc a b ↔ a ≤ x ∧ x ≤ b) : LocallyFiniteOrder α
--|   A constructor from a definition of `Finset.Icc` alone, the other ones being derived by
--|   removing the ends. As opposed to `LocallyFiniteOrder.ofIcc`, this one requires `DecidableLE`
--|   but only `Preorder`.
-- total

--| def LocallyFiniteOrder.ofIcc.{u_1} (α : Type u_1) [PartialOrder α] [DecidableEq α]
--|    (finsetIcc : α → α → Finset α)
--|    (mem_Icc : ∀ (a b x : α), x ∈ finsetIcc a b ↔ a ≤ x ∧ x ≤ b) : LocallyFiniteOrder α
--|   A constructor from a definition of `Finset.Icc` alone, the other ones being derived by
--|   removing the ends. As opposed to `LocallyFiniteOrder.ofIcc'`, this one requires `PartialOrder`
--|   but only `DecidableEq`.
-- total

--| def LocallyFiniteOrderTop.ofIci'.{u_1} (α : Type u_1) [Preorder α] [DecidableLE α]
--|    (finsetIci : α → Finset α) (mem_Ici : ∀ (a x : α), x ∈ finsetIci a ↔ a ≤ x) :
--|    LocallyFiniteOrderTop α
--|   A constructor from a definition of `Finset.Ici` alone, the other ones being derived by
--|   removing the ends. As opposed to `LocallyFiniteOrderTop.ofIci`, this one requires
--|   `DecidableLE` but only `Preorder`.
-- total

--| def LocallyFiniteOrderBot.ofIic'.{u_1} (α : Type u_1) [Preorder α] [DecidableLE α]
--|    (finsetIic : α → Finset α) (mem_Iic : ∀ (a x : α), x ∈ finsetIic a ↔ x ≤ a) :
--|    LocallyFiniteOrderBot α
--|   A constructor from a definition of `Finset.Iic` alone, the other ones being derived by
--|   removing the ends. As opposed to `LocallyFiniteOrderBot.ofIic`, this one requires
--|   `DecidableLE` but only `Preorder`.
-- total

--| def LocallyFiniteOrderTop.ofIci.{u_1} (α : Type u_1) [PartialOrder α] [DecidableEq α]
--|    (finsetIci : α → Finset α) (mem_Ici : ∀ (a x : α), x ∈ finsetIci a ↔ a ≤ x) :
--|    LocallyFiniteOrderTop α
--|   A constructor from a definition of `Finset.Ici` alone, the other ones being derived by
--|   removing the ends. As opposed to `LocallyFiniteOrderTop.ofIci'`, this one requires
--|   `PartialOrder` but only `DecidableEq`.
-- total

--| def LocallyFiniteOrderBot.ofIic.{u_1} (α : Type u_1) [PartialOrder α] [DecidableEq α]
--|    (finsetIic : α → Finset α) (mem_Iic : ∀ (a x : α), x ∈ finsetIic a ↔ x ≤ a) :
--|    LocallyFiniteOrderBot α
--|   A constructor from a definition of `Finset.Iic` alone, the other ones being derived by
--|   removing the ends. As opposed to `LocallyFiniteOrderBot.ofIic'`, this one requires
--|   `PartialOrder` but only `DecidableEq`.
-- total

--| abbrev IsEmpty.toLocallyFiniteOrder.{u_1} {α : Type u_1} [Preorder α] [IsEmpty α] :
--|    LocallyFiniteOrder α
--|   An empty type is locally finite.
--|
--|   This is not an instance as it would not be defeq to more specific instances.
-- total

--| abbrev IsEmpty.toLocallyFiniteOrderTop.{u_1} {α : Type u_1} [Preorder α] [IsEmpty α] :
--|    LocallyFiniteOrderTop α
--|   An empty type is locally finite.
--|
--|   This is not an instance as it would not be defeq to more specific instances.
-- total

--| abbrev IsEmpty.toLocallyFiniteOrderBot.{u_1} {α : Type u_1} [Preorder α] [IsEmpty α] :
--|    LocallyFiniteOrderBot α
--|   An empty type is locally finite.
--|
--|   This is not an instance as it would not be defeq to more specific instances.
-- total

--| def Finset.Icc.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Finset α
--|   The finset $[a, b]$ of elements `x` such that `a ≤ x` and `x ≤ b`. Basically `Set.Icc a b` as
--|   a finset.
-- total

--| def Finset.Ico.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Finset α
--|   The finset $[a, b)$ of elements `x` such that `a ≤ x` and `x < b`. Basically `Set.Ico a b` as
--|   a finset.
-- total

--| def Finset.Ioc.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Finset α
--|   The finset $(a, b]$ of elements `x` such that `a < x` and `x ≤ b`. Basically `Set.Ioc a b` as
--|   a finset.
-- total

--| def Finset.Ioo.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Finset α
--|   The finset $(a, b)$ of elements `x` such that `a < x` and `x < b`. Basically `Set.Ioo a b` as
--|   a finset.
-- total

--| def Finset.Ici.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderTop α] (a : α) :
--|    Finset α
--|   The finset $[a, ∞)$ of elements `x` such that `a ≤ x`. Basically `Set.Ici a` as a finset.
-- total

--| def Finset.Iic.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderBot α] (a : α) :
--|    Finset α
--|   The finset $(-∞, b]$ of elements `x` such that `x ≤ b`. Basically `Set.Iic b` as a finset.
-- total

--| def Finset.Ioi.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderTop α] (a : α) :
--|    Finset α
--|   The finset $(a, ∞)$ of elements `x` such that `a < x`. Basically `Set.Ioi a` as a finset.
-- total

--| def Finset.Iio.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderBot α] (a : α) :
--|    Finset α
--|   The finset $(-∞, b)$ of elements `x` such that `x < b`. Basically `Set.Iio b` as a finset.
-- total

--| instance LocallyFiniteOrder.toLocallyFiniteOrderTop.{u_1} {α : Type u_1} [Preorder α]
--|    [LocallyFiniteOrder α] [OrderTop α] : LocallyFiniteOrderTop α

--| instance LocallyFiniteOrder.toLocallyFiniteOrderBot.{u_1} {α : Type u_1} [Preorder α]
--|    [LocallyFiniteOrder α] [OrderBot α] : LocallyFiniteOrderBot α

--| def Finset.uIcc.{u_1} {α : Type u_1} [Lattice α] [LocallyFiniteOrder α] (a b : α) :
--|    Finset α
--|   `Finset.uIcc a b` is the set of elements lying between `a` and `b`, with `a` and `b` included.
--|   Note that we define it more generally in a lattice as `Finset.Icc (a ⊓ b) (a ⊔ b)`. In a
--|   product type, `Finset.uIcc` corresponds to the bounding box of the two elements.
-- total

--| instance Set.instFintypeIcc.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α]
--|    (a b : α) : Fintype ↑(Set.Icc a b)

--| instance Set.instFintypeIoc.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α]
--|    (b a : α) : Fintype ↑(Set.Ioc b a)

--| instance Set.instFintypeIco.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α]
--|    (a b : α) : Fintype ↑(Set.Ico a b)

--| instance Set.instFintypeIoo.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α]
--|    (a b : α) : Fintype ↑(Set.Ioo a b)

--| instance Set.instFintypeIci.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderTop α]
--|    (a : α) : Fintype ↑(Set.Ici a)

--| instance Set.instFintypeIic.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderBot α]
--|    (a : α) : Fintype ↑(Set.Iic a)

--| instance Set.instFintypeIoi.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderTop α]
--|    (a : α) : Fintype ↑(Set.Ioi a)

--| instance Set.instFintypeIio.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderBot α]
--|    (a : α) : Fintype ↑(Set.Iio a)

--| instance Set.fintypeUIcc.{u_1} {α : Type u_1} [Lattice α] [LocallyFiniteOrder α] (a b : α) :
--|    Fintype ↑(Set.uIcc a b)

--| def LocallyFiniteOrder.ofFiniteIcc.{u_1} {α : Type u_1} [Preorder α]
--|    (h : ∀ (a b : α), (Set.Icc a b).Finite) : LocallyFiniteOrder α
--|   A noncomputable constructor from the finiteness of all closed intervals.
-- total

--| abbrev Fintype.toLocallyFiniteOrder.{u_1} {α : Type u_1} [Preorder α] [Fintype α]
--|    [DecidableLT α] [DecidableLE α] : LocallyFiniteOrder α
--|   A fintype is a locally finite order.
--|
--|   This is not an instance as it would not be defeq to better instances such as
--|   `Fin.locallyFiniteOrder`.
-- total

--| def OrderEmbedding.locallyFiniteOrder.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [Preorder α] [Preorder β] [LocallyFiniteOrder β] (f : α ↪o β) : LocallyFiniteOrder α
--|   Given an order embedding `α ↪o β`, pulls back the `LocallyFiniteOrder` on `β` to `α`.
-- total

--| instance OrderDual.instLocallyFiniteOrder.{u_1} {α : Type u_1} [Preorder α]
--|    [LocallyFiniteOrder α] : LocallyFiniteOrder αᵒᵈ

--| instance OrderDual.instLocallyFiniteOrderBot.{u_1} {α : Type u_1} [Preorder α]
--|    [LocallyFiniteOrderTop α] : LocallyFiniteOrderBot αᵒᵈ

--| instance OrderDual.instLocallyFiniteOrderTop.{u_1} {α : Type u_1} [Preorder α]
--|    [LocallyFiniteOrderBot α] : LocallyFiniteOrderTop αᵒᵈ

--| instance Prod.instLocallyFiniteOrder.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Preorder α]
--|    [Preorder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableLE (α × β)] :
--|    LocallyFiniteOrder (α × β)

--| instance Prod.instLocallyFiniteOrderBot.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Preorder α]
--|    [Preorder β] [LocallyFiniteOrderBot α] [LocallyFiniteOrderBot β]
--|    [DecidableLE (α × β)] : LocallyFiniteOrderBot (α × β)

--| instance Prod.instLocallyFiniteOrderTop.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Preorder α]
--|    [Preorder β] [LocallyFiniteOrderTop α] [LocallyFiniteOrderTop β]
--|    [DecidableLE (α × β)] : LocallyFiniteOrderTop (α × β)

--| def WithTop.insertTop.{u_1} {α : Type u_1} : Finset α ↪o Finset (WithTop α)
--|   Given a finset on `α`, lift it to being a finset on `WithTop α` using `WithTop.some` and then
--|   insert `⊤`.
-- total

--| def WithBot.insertBot.{u_1} {α : Type u_1} : Finset α ↪o Finset (WithBot α)
--|   Given a finset on `α`, lift it to being a finset on `WithBot α` using `WithBot.some` and then
--|   insert `⊥`.
-- total

--| instance WithTop.instLocallyFiniteOrder.{u_1} (α : Type u_1) [PartialOrder α] [OrderTop α]
--|    [LocallyFiniteOrder α] : LocallyFiniteOrder (WithTop α)

--| instance WithBot.instLocallyFiniteOrder.{u_1} (α : Type u_1) [PartialOrder α] [OrderBot α]
--|    [LocallyFiniteOrder α] : LocallyFiniteOrder (WithBot α)

--| abbrev OrderIso.locallyFiniteOrder.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Preorder α]
--|    [Preorder β] [LocallyFiniteOrder β] (f : α ≃o β) : LocallyFiniteOrder α
--|   Transfer `LocallyFiniteOrder` across an `OrderIso`.
-- total

--| abbrev OrderIso.locallyFiniteOrderTop.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Preorder α]
--|    [Preorder β] [LocallyFiniteOrderTop β] (f : α ≃o β) : LocallyFiniteOrderTop α
--|   Transfer `LocallyFiniteOrderTop` across an `OrderIso`.
-- total

--| abbrev OrderIso.locallyFiniteOrderBot.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Preorder α]
--|    [Preorder β] [LocallyFiniteOrderBot β] (f : α ≃o β) : LocallyFiniteOrderBot α
--|   Transfer `LocallyFiniteOrderBot` across an `OrderIso`.
-- total

--| instance Subtype.instLocallyFiniteOrder.{u_1} {α : Type u_1} [Preorder α] (p : α → Prop)
--|    [DecidablePred p] [LocallyFiniteOrder α] : LocallyFiniteOrder (Subtype p)

--| instance Subtype.instLocallyFiniteOrderBot.{u_1} {α : Type u_1} [Preorder α] (p : α → Prop)
--|    [DecidablePred p] [LocallyFiniteOrderBot α] : LocallyFiniteOrderBot (Subtype p)

--| instance Subtype.instLocallyFiniteOrderTop.{u_1} {α : Type u_1} [Preorder α] (p : α → Prop)
--|    [DecidablePred p] [LocallyFiniteOrderTop α] : LocallyFiniteOrderTop (Subtype p)

--| instance instLocallyFiniteOrderBotSubtypeLeOfDecidableLEOfLocallyFiniteOrder.{u_1}
--|    {α : Type u_1} [Preorder α] {y : α} [DecidableLE α] [LocallyFiniteOrder α] :
--|    LocallyFiniteOrderBot { x // y ≤ x }

--| instance instLocallyFiniteOrderTopSubtypeLeOfDecidableLEOfLocallyFiniteOrder.{u_1}
--|    {α : Type u_1} [Preorder α] {y : α} [DecidableLE α] [LocallyFiniteOrder α] :
--|    LocallyFiniteOrderTop { x // x ≤ y }

--| instance instLocallyFiniteOrderBotSubtypeLtOfDecidableLTOfLocallyFiniteOrder.{u_1}
--|    {α : Type u_1} [Preorder α] {y : α} [DecidableLT α] [LocallyFiniteOrder α] :
--|    LocallyFiniteOrderBot { x // y < x }

--| instance instLocallyFiniteOrderTopSubtypeLtOfDecidableLTOfLocallyFiniteOrder.{u_1}
--|    {α : Type u_1} [Preorder α] {y : α} [DecidableLT α] [LocallyFiniteOrder α] :
--|    LocallyFiniteOrderTop { x // x < y }

--| abbrev LocallyFiniteOrder.ofOrderIsoClass.{u_3, u_4, u_5} {F : Type u_3} {M : Type u_4}
--|    {N : Type u_5} [Preorder M] [Preorder N] [EquivLike F M N] [OrderIsoClass F M N]
--|    (f : F) [LocallyFiniteOrder N] : LocallyFiniteOrder M
--|   A `LocallyFiniteOrder` can be transferred across an order isomorphism.
-- total

/-! ## Tags of operations not declared in this module -/
