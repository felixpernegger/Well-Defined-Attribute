module

public import Mathlib.SetTheory.Ordinal.FixedPoint
import all Mathlib.SetTheory.Ordinal.FixedPoint
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Log
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.Family

/-!
# Well-definedness tags for `Mathlib.SetTheory.Ordinal.FixedPoint`

Mirror of `Mathlib.SetTheory.Ordinal.FixedPoint` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.SetTheory.Ordinal.FixedPoint`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Ordinal.nfpFamily.{u, u_1} {ι : Type u_1} (f : ι → Ordinal.{u} → Ordinal.{u})
--|    (a : Ordinal.{u}) : Ordinal.{u}
--|   The next common fixed point, at least `a`, for a family of normal functions.
--|
--|   This is defined for any family of functions, as the supremum of all values reachable by
--|   applying finitely many functions in the family to `a`.
--|
--|   `Ordinal.nfpFamily_fp` shows this is a fixed point, `Ordinal.le_nfpFamily` shows it's at least
--|   `a`, and `Ordinal.nfpFamily_le_fp` shows this is the least ordinal with these properties.
-- Questionable: documented as the supremum for any family, but it is the
-- next common fixed point only for normal functions (as `nfp`), and the `iSup` is junk `0` for
-- unbounded (non-small) families.
declare_well_defined {ι : Type*} (f : ι → Ordinal → Ordinal) (a : Ordinal) :
  Ordinal.nfpFamily f a if
    [∀ i, Order.IsNormal (f i), BddAbove (Set.range fun l : List ι => List.foldr f a l)] by
  · exact ⟨[]⟩

--| def Ordinal.derivFamily.{u, u_1} {ι : Type u_1} (f : ι → Ordinal.{u} → Ordinal.{u})
--|    (o : Ordinal.{u}) : Ordinal.{u}
--|   The derivative of a family of normal functions is the sequence of their common fixed points.
--|
--|   This is defined for all functions such that `Ordinal.derivFamily_zero`,
--|   `Ordinal.derivFamily_add_one`, and `Ordinal.derivFamily_limit` are satisfied.
-- Questionable: documented for all functions via its recursion equations,
-- but it enumerates common fixed points only for normal functions (as `deriv`), and it uses the
-- `nfpFamily`, which is junk for unbounded families.
-- trusted: false obligation, the body needs `BddAbove (Set.range g)` for an arbitrary function `g`
-- in the limit case
declare_well_defined trusted {ι : Type*} (f : ι → Ordinal → Ordinal) (o : Ordinal) :
  Ordinal.derivFamily f o if
    [∀ i, Order.IsNormal (f i), ∀ a, BddAbove (Set.range fun l : List ι => List.foldr f a l)]

--| def Ordinal.nfp.{u_1} (f : Ordinal.{u_1} → Ordinal.{u_1}) : Ordinal.{u_1} → Ordinal.{u_1}
--|   The next fixed point function, the least fixed point of the normal function `f`, at least `a`.
--|
--|   This is defined as `nfpFamily` applied to a family consisting only of `f`.
declare_well_defined (f : Ordinal → Ordinal) (a : Ordinal) : Ordinal.nfp f a
    if Order.IsNormal f by
  · exact Ordinal.bddAbove_of_small

--| def Ordinal.deriv.{u_1} (f : Ordinal.{u_1} → Ordinal.{u_1}) :
--|    Ordinal.{u_1} → Ordinal.{u_1}
--|   The derivative of a normal function `f` is the sequence of fixed points of `f`.
--|
--|   This is defined as `Ordinal.derivFamily` applied to a trivial family consisting only of `f`.
declare_well_defined (f : Ordinal → Ordinal) (o : Ordinal) : Ordinal.deriv f o
    if Order.IsNormal f by
  · exact fun a => Ordinal.bddAbove_of_small

/-! ## Tags of operations not declared in this module -/
