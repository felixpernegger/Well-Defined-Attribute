import Mathlib.Algebra.BigOperators.Finsupp.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Notation.Indicator
import WellDefinedMathlibNew.Mathlib.Data.Finset.Max
import WellDefinedMathlibNew.Mathlib.Data.Finset.Powerset
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Finsupp.Basic`

Mirror of `Mathlib.Algebra.BigOperators.Finsupp.Basic` (see `old/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.BigOperators.Finsupp.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finsupp.prod.{u_1, u_8, u_10} {α : Type u_1} {M : Type u_8} {N : Type u_10} [Zero M]
--|    [CommMonoid N] (f : α →₀ M) (g : α → M → N) : N
--|   `prod f g` is the product of `g a (f a)` over the support of `f`.
-- total

--| def Finsupp.sum.{u_1, u_8, u_10} {α : Type u_1} {M : Type u_8} {N : Type u_10} [Zero M]
--|    [AddCommMonoid N] (f : α →₀ M) (g : α → M → N) : N
--|   `sum f g` is the sum of `g a (f a)` over the support of `f`.
-- total

--| def Finsupp.liftAddHom.{u_1, u_8, u_10} {α : Type u_1} {M : Type u_8} {N : Type u_10}
--|    [AddZeroClass M] [AddCommMonoid N] : (α → M →+ N) ≃+ ((α →₀ M) →+ N)
--|   The canonical isomorphism between families of additive monoid homomorphisms `α → (M →+ N)` and
--|   monoid homomorphisms `(α →₀ M) →+ N`.
-- total

/-! ## Tags of operations not declared in this module -/
