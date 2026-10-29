module

public import Mathlib.SetTheory.Ordinal.Family
import all Mathlib.SetTheory.Ordinal.Family
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Well-definedness tags for `Mathlib.SetTheory.Ordinal.Family`

Mirror of `Mathlib.SetTheory.Ordinal.Family` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.SetTheory.Ordinal.Family`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Ordinal.bfamilyOfFamily'.{u, u_1} {α : Type u_1} {ι : Type u} (r : ι → ι → Prop)
--|    [IsWellOrder ι r] (f : ι → α) (a : Ordinal.{u}) : a < Ordinal.type r → α
--|   Converts a family indexed by a `Type u` to one indexed by an `Ordinal.{u}` using a specified
--|   well-ordering.
-- skip: deprecated (since 2026-03/04)

--| def Ordinal.bfamilyOfFamily.{u, u_1} {α : Type u_1} {ι : Type u} :
--|    (ι → α) → (a : Ordinal.{u}) → a < Ordinal.type WellOrderingRel → α
--|   Converts a family indexed by a `Type u` to one indexed by an `Ordinal.{u}` using a well-
--|   ordering given by the axiom of choice.
-- skip: deprecated (since 2026-03/04)

--| def Ordinal.familyOfBFamily'.{u, u_1} {α : Type u_1} {ι : Type u} (r : ι → ι → Prop)
--|    [IsWellOrder ι r] {o : Ordinal.{u}} (ho : Ordinal.type r = o)
--|    (f : (a : Ordinal.{u}) → a < o → α) : ι → α
--|   Converts a family indexed by an `Ordinal.{u}` to one indexed by a `Type u` using a specified
--|   well-ordering.
-- skip: deprecated (since 2026-03/04)

--| def Ordinal.familyOfBFamily.{u_1, u_3} {α : Type u_1} (o : Ordinal.{u_3})
--|    (f : (a : Ordinal.{u_3}) → a < o → α) : o.ToType → α
--|   Converts a family indexed by an `Ordinal.{u}` to one indexed by a `Type u` using a well-
--|   ordering given by the axiom of choice.
-- skip: deprecated (since 2026-03/04)

--| def Ordinal.brange.{u_1, u_3} {α : Type u_1} (o : Ordinal.{u_3})
--|    (f : (a : Ordinal.{u_3}) → a < o → α) : Set α
--|   The range of a family indexed by ordinals.
-- skip: deprecated (since 2026-03/04)

--| def Ordinal.bsup.{u, v} (o : Ordinal.{u})
--|    (f : (a : Ordinal.{u}) → a < o → Ordinal.{max u v}) : Ordinal.{max u v}
--|   The supremum of a family of ordinals indexed by the set of ordinals less than some `o :
--|   Ordinal.{u}`. This is a special case of `iSup` over the family provided by `familyOfBFamily`.
-- skip: deprecated (since 2026-03/04)

--| def Ordinal.lsub.{u, v} {ι : Type u} (f : ι → Ordinal.{max u v}) : Ordinal.{max u v}
--|   The least strict upper bound of a family of ordinals.
-- skip: deprecated (since 2026-03/04)

--| def Ordinal.blsub.{u, v} (o : Ordinal.{u})
--|    (f : (a : Ordinal.{u}) → a < o → Ordinal.{max u v}) : Ordinal.{max u v}
--|   The least strict upper bound of a family of ordinals indexed by the set of ordinals less than
--|   some `o : Ordinal.{u}`.
-- skip: deprecated (since 2026-03/04)

/-! ## Tags of operations not declared in this module -/
