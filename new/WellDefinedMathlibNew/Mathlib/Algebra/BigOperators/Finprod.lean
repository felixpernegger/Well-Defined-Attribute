import Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Notation.Indicator
import WellDefinedMathlibNew.Mathlib.Data.Finset.Max
import WellDefinedMathlibNew.Mathlib.Data.Finset.Powerset
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs
import WellDefinedMathlibNew.Mathlib.Data.PNat.Basic
import WellDefinedMathlibNew.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Finprod`

Mirror of `Mathlib.Algebra.BigOperators.Finprod` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.BigOperators.Finprod`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def finsum.{u_6, u_7} {M : Type u_6} {α : Sort u_7} [AddCommMonoid M] (f : α → M) : M
--|   Sum of `f x` as `x` ranges over the elements of the support of `f`, if it's finite. Zero
--|   otherwise.
-- `α` is a `Sort`, so the condition is stated on `f ∘ PLift.down`, exactly as in the definition.
declare_well_defined {M : Type*} {α : Sort*} [AddCommMonoid M] (f : α → M) :
    finsum f if Function.HasFiniteSupport (f ∘ PLift.down)

--| def finprod.{u_6, u_7} {M : Type u_6} {α : Sort u_7} [CommMonoid M] (f : α → M) : M
--|   Product of `f x` as `x` ranges over the elements of the multiplicative support of `f`, if it's
--|   finite. One otherwise.
declare_well_defined {M : Type*} {α : Sort*} [CommMonoid M] (f : α → M) :
    finprod f if Function.HasFiniteMulSupport (f ∘ PLift.down)

/-! ## Tags of operations not declared in this module -/
