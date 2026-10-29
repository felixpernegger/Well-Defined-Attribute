module

public import FormalConjecturesForMathlib.Combinatorics.SetFamily.UnionFree
import all FormalConjecturesForMathlib.Combinatorics.SetFamily.UnionFree
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Data.Set.Triplewise

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SetFamily.UnionFree`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SetFamily.UnionFree` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SetFamily.UnionFree`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.UnionFree.{u_1} {α : Type u_1} [DecidableEq α] (F : Finset (Finset α)) : Prop
--|   A family `F` of finsets is *union-free* if there are no solutions to `A ∪ B = C` with `A`,
--|   `B`, `C` distinct members of `F`.
-- total

--| def Finset.SubfamilyUnionFree.{u_1} {α : Type u_1} [DecidableEq α]
--|    (F : Finset (Finset α)) : Prop
--|   A family `F` of finsets is *subfamily union-free* if no member is the union of a nonempty
--|   subfamily of the others. This is the arbitrary-subfamily strengthening of `UnionFree`, which
--|   only rules out unions of two members.
-- total

/-! ## Tags of operations not declared in this module -/
