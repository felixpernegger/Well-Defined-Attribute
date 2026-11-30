module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.SetNotation
public import WellDefinedMathlib.Mathlib.Order.SymmDiff
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Order.ConditionallyCompleteLattice.Basic`

Mirror of `Mathlib.Order.ConditionallyCompleteLattice.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Order.ConditionallyCompleteLattice.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance WithTop.instSupSet.{u_1} {α : Type u_1} [LE α] [SupSet α] : SupSet (WithTop α)

--| instance WithBot.instInfSet.{u_1} {α : Type u_1} [LE α] [InfSet α] : InfSet (WithBot α)

--| instance WithBot.instSupSet.{u_1} {α : Type u_1} [LE α] [SupSet α] : SupSet (WithBot α)

--| instance WithTop.instInfSet.{u_1} {α : Type u_1} [LE α] [InfSet α] : InfSet (WithTop α)

--| instance ConditionallyCompleteLinearOrder.toLinearOrder.{u_1} {α : Type u_1}
--|    [h : ConditionallyCompleteLinearOrder α] : LinearOrder α

--| instance CompleteLattice.toConditionallyCompleteLattice.{u_1} {α : Type u_1}
--|    [CompleteLattice α] : ConditionallyCompleteLattice α

--| instance CompleteLinearOrder.toConditionallyCompleteLinearOrderBot.{u_5} {α : Type u_5}
--|    [h : CompleteLinearOrder α] : ConditionallyCompleteLinearOrderBot α

--| instance OrderDual.instConditionallyCompleteLattice.{u_5} (α : Type u_5)
--|    [ConditionallyCompleteLattice α] : ConditionallyCompleteLattice αᵒᵈ

--| instance OrderDual.instConditionallyCompleteLinearOrder.{u_5} (α : Type u_5)
--|    [ConditionallyCompleteLinearOrder α] : ConditionallyCompleteLinearOrder αᵒᵈ

--| instance ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.{u_1} {α : Type u_1}
--|    [ConditionallyCompleteLattice α] : ConditionallyCompletePartialOrder α

--| instance Pi.conditionallyCompleteLattice.{u_5, u_6} {ι : Type u_5} {α : ι → Type u_6}
--|    [(i : ι) → ConditionallyCompleteLattice (α i)] :
--|    ConditionallyCompleteLattice ((i : ι) → α i)

--| instance WithTop.instCompleteLinearOrder.{u_1} {α : Type u_1}
--|    [ConditionallyCompleteLinearOrderBot α] : CompleteLinearOrder (WithTop α)

--| instance WithTop.conditionallyCompleteLattice.{u_5} {α : Type u_5}
--|    [ConditionallyCompleteLattice α] : ConditionallyCompleteLattice (WithTop α)

--| instance WithBot.conditionallyCompleteLattice.{u_5} {α : Type u_5}
--|    [ConditionallyCompleteLattice α] : ConditionallyCompleteLattice (WithBot α)

--| instance instCompleteLatticeWithBot.{u_1} {α : Type u_1} [CompleteLattice α] :
--|    CompleteLattice (WithBot α)

--| instance instCompleteLatticeWithTop.{u_1} {α : Type u_1} [CompleteLattice α] :
--|    CompleteLattice (WithTop α)

--| instance instCompleteLinearOrderWithBot.{u_1} {α : Type u_1} [CompleteLinearOrder α] :
--|    CompleteLinearOrder (WithBot α)

--| instance instConditionallyCompleteLinearOrderWithTop.{u_1} {α : Type u_1}
--|    [ConditionallyCompleteLinearOrder α] : ConditionallyCompleteLinearOrder (WithTop α)

--| instance instConditionallyCompleteLinearOrderBotWithBotOfConditionallyCompleteLinearOrder.{u_1}
--|    {α : Type u_1} [ConditionallyCompleteLinearOrder α] :
--|    ConditionallyCompleteLinearOrderBot (WithBot α)

--| instance WithBot.WithTop.completeLattice.{u_5} {α : Type u_5}
--|    [ConditionallyCompleteLattice α] : CompleteLattice (WithBot (WithTop α))

--| instance WithTop.WithBot.completeLattice.{u_5} {α : Type u_5}
--|    [ConditionallyCompleteLattice α] : CompleteLattice (WithTop (WithBot α))

--| instance WithBot.WithTop.completeLinearOrder.{u_5} {α : Type u_5}
--|    [ConditionallyCompleteLinearOrder α] : CompleteLinearOrder (WithBot (WithTop α))

/-! ## Tags of operations not declared in this module -/

-- With `⊥`, `sSup ∅ = ⊥` is the honest least upper bound and every set is bounded below; without
-- `⊤`, `sInf ∅` has no greatest lower bound (`Nat.sInf_empty : sInf ∅ = 0` is junk). The
-- conditions are the hypotheses of Mathlib's lemmas (`le_csSup`, `Nat.sInf_mem`).
-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [ConditionallyCompleteLinearOrderBot α] (s : Set α) :
  sSup s if [BddAbove s]

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [ConditionallyCompleteLinearOrderBot α] (s : Set α) :
  sInf s if [s.Nonempty]

-- Indexed suprema and infima, as `sSup` and `sInf`.
declare_well_defined {α : Type*} {ι : Sort*} [ConditionallyCompleteLinearOrderBot α]
    (f : ι → α) :
  iSup f if [BddAbove (Set.range f)]

declare_well_defined {α : Type*} {ι : Sort*} [ConditionallyCompleteLinearOrderBot α]
    (f : ι → α) :
  iInf f if [Nonempty ι] by
  have := h_wd
  exact Set.range_nonempty f
