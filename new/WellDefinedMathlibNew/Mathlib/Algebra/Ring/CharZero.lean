import Mathlib.Algebra.Ring.CharZero
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Equiv.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlibNew.Mathlib.Logic.Embedding.Basic
import WellDefinedMathlibNew.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Algebra.Ring.CharZero`

Mirror of `Mathlib.Algebra.Ring.CharZero` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Ring.CharZero`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.castEmbedding.{u_2} {R : Type u_2} [AddMonoidWithOne R] [CharZero R] : ℕ ↪ R
--|   `Nat.cast` as an embedding into monoids of characteristic `0`.
-- total

/-! ## Tags of operations not declared in this module -/
