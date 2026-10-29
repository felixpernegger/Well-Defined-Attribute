module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import all Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Finsupp.Basic`

Mirror of `Mathlib.Algebra.BigOperators.Finsupp.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Algebra.BigOperators.Finsupp.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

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
