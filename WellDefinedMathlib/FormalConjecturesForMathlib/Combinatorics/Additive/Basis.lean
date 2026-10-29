module

public import FormalConjecturesForMathlib.Combinatorics.Additive.Basis
import all FormalConjecturesForMathlib.Combinatorics.Additive.Basis
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.Interval.Finset.Defs
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Additive.Basis`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Additive.Basis` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Additive.Basis`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.IsMulBasisOfOrder.{u_1} {M : Type u_1} [CommMonoid M] (A : Set M) (n : ℕ) : Prop
--|   A set `A : Set M` is a multiplicative basis of order `n` if any element `a : M` can be
--|   expressed as a product of `n` elements lying in `A`.
-- total

--| def Set.IsAddBasisOfOrder.{u_1} {M : Type u_1} [AddCommMonoid M] (A : Set M) (n : ℕ) :
--|    Prop
--|   A set `A : Set M` is an additive basis of order `n` if for any element `a : M`, it can be
--|   expressed as a sum of `n` elements lying in `A`.
-- total

--| def Set.IsMulBasis.{u_1} {M : Type u_1} [CommMonoid M] (A : Set M) : Prop
--|   A multiplicative basis of some order.
-- total

--| def Set.IsAddBasis.{u_1} {M : Type u_1} [AddCommMonoid M] (A : Set M) : Prop
--|   An additive basis of some order.
-- total

--| def Set.IsAsymptoticMulBasisOfOrder.{u_1} {M : Type u_1} [CommMonoid M] (A : Set M)
--|    (n : ℕ) : Prop
--|   A set `A : Set M` is an asymptotic multiplicative basis of order `n` if the elements that can
--|   be expressed as a product of `n` elements lying in `A` is cofinite.
-- total

--| def Set.IsAsymptoticAddBasisOfOrder.{u_1} {M : Type u_1} [AddCommMonoid M] (A : Set M)
--|    (n : ℕ) : Prop
--|   A set `A : Set M` is an asymptotic additive basis of order `n` if the elements that can be
--|   expressed as a sum of `n` elements lying in `A` is cofinite.
-- total

--| def Set.IsAsymptoticMulBasis.{u_1} {M : Type u_1} [CommMonoid M] (A : Set M) : Prop
--|   An asymptotic multiplicative basis of some order.
-- total

--| def Set.IsAsymptoticAddBasis.{u_1} {M : Type u_1} [AddCommMonoid M] (A : Set M) : Prop
--|   An asymptotic additive basis of some order.
-- total

--| def Set.IsWeakMulBasisOfOrder.{u_1} {M : Type u_1} [CommMonoid M] (A : Set M) (n : ℕ) :
--|    Prop
--|   A set `A : Set M` is a weak multiplicative basis of order `n` if any element `a : M` can be
--|   expressed as a product of at most `n` elements lying in `A`.
-- total

--| def Set.IsWeakAddBasisOfOrder.{u_1} {M : Type u_1} [AddCommMonoid M] (A : Set M) (n : ℕ) :
--|    Prop
--|   A set `A : Set M` is a weak additive basis of order `n` if for any element `a : M`, it can be
--|   expressed as a sum of at most `n` elements lying in `A`.
-- total

--| def Set.IsWeakMulBasis.{u_1} {M : Type u_1} [CommMonoid M] (A : Set M) : Prop
--|   A weak multiplicative basis of some order.
-- total

--| def Set.IsWeakAddBasis.{u_1} {M : Type u_1} [AddCommMonoid M] (A : Set M) : Prop
--|   A weak additive basis of some order.
-- total

/-! ## Tags of operations not declared in this module -/
