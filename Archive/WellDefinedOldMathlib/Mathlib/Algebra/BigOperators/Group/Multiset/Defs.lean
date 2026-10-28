import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Multiset.Filter

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Group.Multiset.Defs`

Mirror of `Mathlib.Algebra.BigOperators.Group.Multiset.Defs` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.BigOperators.Group.Multiset.Defs`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Multiset.prod.{u_2} {M : Type u_2} [CommMonoid M] : Multiset M → M
--|   Product of a multiset given a commutative monoid structure on `M`. `prod {a, b, c} = a * b *
--|   c`
-- total

--| def Multiset.sum.{u_2} {M : Type u_2} [AddCommMonoid M] : Multiset M → M
--|   Sum of a multiset given a commutative additive monoid structure on `M`. `sum {a, b, c} = a + b
--|   + c`
-- total

/-! ## Tags of operations not declared in this module -/
