import Mathlib.SetTheory.Ordinal.FixedPoint
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedMathlib.Mathlib.Data.Fintype.Card
import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Ordinal.FixedPoint`

Mirror of `Mathlib.SetTheory.Ordinal.FixedPoint` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.SetTheory.Ordinal.FixedPoint`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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

--| def Ordinal.derivFamily.{u, u_1} {ι : Type u_1} (f : ι → Ordinal.{u} → Ordinal.{u})
--|    (o : Ordinal.{u}) : Ordinal.{u}
--|   The derivative of a family of normal functions is the sequence of their common fixed points.
--|
--|   This is defined for all functions such that `Ordinal.derivFamily_zero`,
--|   `Ordinal.derivFamily_add_one`, and `Ordinal.derivFamily_limit` are satisfied.

--| def Ordinal.nfp.{u_1} (f : Ordinal.{u_1} → Ordinal.{u_1}) : Ordinal.{u_1} → Ordinal.{u_1}
--|   The next fixed point function, the least fixed point of the normal function `f`, at least `a`.
--|
--|   This is defined as `nfpFamily` applied to a family consisting only of `f`.
declare_well_defined (f : Ordinal → Ordinal) (a : Ordinal) : Ordinal.nfp f a if Order.IsNormal f

--| def Ordinal.deriv.{u_1} (f : Ordinal.{u_1} → Ordinal.{u_1}) :
--|    Ordinal.{u_1} → Ordinal.{u_1}
--|   The derivative of a normal function `f` is the sequence of fixed points of `f`.
--|
--|   This is defined as `Ordinal.derivFamily` applied to a trivial family consisting only of `f`.
declare_well_defined (f : Ordinal → Ordinal) (o : Ordinal) : Ordinal.deriv f o if Order.IsNormal f

/-! ## Tags of operations not declared in this module -/
