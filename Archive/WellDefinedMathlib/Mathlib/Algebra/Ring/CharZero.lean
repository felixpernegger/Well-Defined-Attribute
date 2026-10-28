import Mathlib.Algebra.Ring.CharZero
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Algebra.Ring.CharZero`

Mirror of `Mathlib.Algebra.Ring.CharZero` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Ring.CharZero`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.castEmbedding.{u_2} {R : Type u_2} [AddMonoidWithOne R] [CharZero R] : ℕ ↪ R
--|   `Nat.cast` as an embedding into monoids of characteristic `0`.
-- total

/-! ## Tags of operations not declared in this module -/
