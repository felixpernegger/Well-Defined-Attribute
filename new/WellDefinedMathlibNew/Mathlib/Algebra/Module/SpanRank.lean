import Mathlib.Algebra.Module.SpanRank
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.GCDMonoid.Finset
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Basic
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlibNew.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.Algebra.Module.SpanRank`

Mirror of `Mathlib.Algebra.Module.SpanRank` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Module.SpanRank`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Submodule.spanRank.{u, u_1} {R : Type u_1} {M : Type u} [Semiring R] [AddCommMonoid M]
--|    [Module R M] (p : Submodule R M) : Cardinal.{u}
--|   The minimum cardinality of a generating set of a submodule as a cardinal.
-- Infimum of cardinals of generating sets, always attained: honest.
-- total

--| def Submodule.spanFinrank.{u, u_1} {R : Type u_1} {M : Type u} [Semiring R]
--|    [AddCommMonoid M] [Module R M] (p : Submodule R M) : ℕ
--|   The minimum cardinality of a generating set of a submodule as a natural number. If no finite
--|   generating set exists, the span rank is defined to be `0`.
-- Questionable: the docstring documents `0` if no finite generating set exists
-- (`spanFinrank_of_not_fg`), as `Module.finrank`.
declare_well_defined {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (p : Submodule R M) :
  Submodule.spanFinrank p if p.FG

--| def Submodule.generators.{u, u_1} {R : Type u_1} {M : Type u} [Semiring R]
--|    [AddCommMonoid M] [Module R M] (p : Submodule R M) : Set M
--|   Generating elements for the submodule of minimum cardinality.
-- total

/-! ## Tags of operations not declared in this module -/
