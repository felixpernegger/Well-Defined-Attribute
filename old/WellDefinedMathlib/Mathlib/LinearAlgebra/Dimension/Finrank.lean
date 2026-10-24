import Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Dimension.Finrank`

Mirror of `Mathlib.LinearAlgebra.Dimension.Finrank` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Dimension.Finrank`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Module.finrank.{u_1, u_2} (R : Type u_1) (M : Type u_2) [Semiring R] [AddCommMonoid M]
--|    [Module R M] : ℕ
--|   The rank of a module as a natural number.
--|
--|   For a finite-dimensional vector space `V` over a field `k`, `Module.finrank k V` is equal to
--|   the dimension of `V` over `k`.
--|
--|   For a general module `M` over a ring `R`, `Module.finrank R M` is defined to be the supremum
--|   of the cardinalities of the `R`-linearly independent subsets of `M`, if this supremum is
--|   …
-- Questionable: `0` for infinite rank is documented as a convention.
declare_well_defined (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
  Module.finrank R M if Module.rank R M < Cardinal.aleph0

/-! ## Tags of operations not declared in this module -/
