module

public import Init.Data.Range.Polymorphic.PRange
import all Init.Data.Range.Polymorphic.PRange
public import WellDefined
public import WellDefinedMathlib.Init.Data.Option.Lemmas

/-!
# Well-definedness tags for `Init.Data.Range.Polymorphic.PRange`

Mirror of `Init.Data.Range.Polymorphic.PRange` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Init.Data.Range.Polymorphic.PRange`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Std.instDecidableEqRcc.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Rcc α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRco.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Rco α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRci.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Rci α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRoc.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Roc α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRoo.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Roo α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRoi.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Roi α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRic.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Ric α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRio.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Rio α✝) : Decidable (x✝ = x✝¹)
-- total

--| def Std.instDecidableEqRii.decEq.{u_1} {α✝ : Type u_1} [DecidableEq α✝]
--|    (x✝ x✝¹ : Std.Rii α✝) : Decidable (x✝ = x✝¹)
-- total

--| instance Std.Rcc.instMembershipOfLE.{u} {α : Type u} [LE α] : Membership α (Std.Rcc α)

--| instance Std.Rco.instMembershipOfLEOfLT.{u} {α : Type u} [LE α] [LT α] :
--|    Membership α (Std.Rco α)

--| instance Std.Rci.instMembershipOfLE.{u} {α : Type u} [LE α] : Membership α (Std.Rci α)

--| instance Std.Roc.instMembershipOfLEOfLT.{u} {α : Type u} [LE α] [LT α] :
--|    Membership α (Std.Roc α)

--| instance Std.Roo.instMembershipOfLT.{u} {α : Type u} [LT α] : Membership α (Std.Roo α)

--| instance Std.Roi.instMembershipOfLT.{u} {α : Type u} [LT α] : Membership α (Std.Roi α)

--| instance Std.Ric.instMembershipOfLE.{u} {α : Type u} [LE α] : Membership α (Std.Ric α)

--| instance Std.Rio.instMembershipOfLT.{u} {α : Type u} [LT α] : Membership α (Std.Rio α)

--| instance Std.Rii.instMembership.{u} {α : Type u} : Membership α (Std.Rii α)

/-! ## Tags of operations not declared in this module -/
