import Mathlib.LinearAlgebra.Dimension.Basic
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Data.Set.Card
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Dimension.Basic`

Mirror of `Mathlib.LinearAlgebra.Dimension.Basic` (see `Archive/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Dimension.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Module.rank.{u_1, u_2} (R : Type u_1) (M : Type u_2) [Semiring R] [AddCommMonoid M]
--|    [Module R M] : Cardinal.{u_2}
--|   The rank of a module, defined as a term of type `Cardinal`.
--|
--|   We define this as the supremum of the cardinalities of linearly independent subsets. The
--|   supremum may not be attained, see https://mathoverflow.net/a/263053.
--|
--|   For a free module over any ring satisfying the strong rank condition (e.g. left-Noetherian
--|   rings, commutative rings, and in particular division rings and fields), this is the same as
--|   …
-- Documented as the supremum of the cardinalities of linearly independent subsets, which is
-- meaningful for every module (`0` for non-faithful modules, where no family is independent).
-- total

/-! ## Tags of operations not declared in this module -/
