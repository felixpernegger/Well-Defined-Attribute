module

public import FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete
import all FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete`

Mirror of `FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def subsetSums.{u_1} {M : Type u_1} [AddCommMonoid M] (A : Set M) : Set M
--|   The set of subset sums of a set `A ⊆ M`.
-- total

--| def subseqSums'.{u_1} {M : Type u_1} [AddCommMonoid M] (A : ℕ → M) : Set M
--|   The set of subset sums of a sequence `ℕ → M`, where repetition is allowed.
-- total

--| def IsAddComplete.{u_1} {M : Type u_1} [AddCommMonoid M] [Preorder M] (A : Set M) : Prop
--|   A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`.
-- total

--| def IsAddStronglyComplete.{u_1} {M : Type u_1} [AddCommMonoid M] [Preorder M]
--|    (A : Set M) : Prop
--|   A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`.
-- total

--| def IsAddStronglyCompleteNatSeq.{u_1} {M : Type u_1} [AddCommMonoid M] [Preorder M]
--|    (A : ℕ → M) : Prop
--|   A sequence `A` is strongly complete if `fun m => A (n + m)` is still complete for all `n`.
-- total

--| def IsAddCompleteNatSeq'.{u_1} {M : Type u_1} [AddCommMonoid M] [Preorder M] (A : ℕ → M) :
--|    Prop
--|   A sequence `A` is complete if every sufficiently large element of `M` is a sum of (not
--|   necessarily distinct) terms of `A`.
-- total

/-! ## Tags of operations not declared in this module -/
