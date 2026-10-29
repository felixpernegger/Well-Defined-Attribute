module

public import Mathlib.LinearAlgebra.Dimension.Basic
import all Mathlib.LinearAlgebra.Dimension.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Dimension.Basic`

Mirror of `Mathlib.LinearAlgebra.Dimension.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Dimension.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
