module

public import FormalConjecturesForMathlib.Combinatorics.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.AP.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Basic`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Basic`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsProductFree.{u_2} {M : Type u_2} [Mul M] (S : Set M) : Prop
--|   A set $S$ is said to be product-free if the product set $S \cdot S$ is disjoint from $S$, i.e.
--|   if the equation $x \cdot y = z$ has no solution with $x, y, z \in S$.
-- total

--| def IsSumFree.{u_2} {M : Type u_2} [Add M] (S : Set M) : Prop
--|   A set $A$ is said to be sum-free if the sumset $A + A$ is disjoint from $A$, i.e. if the
--|   equation $a + b = c$ has no solution with $a, b, c \in A$.
-- total

--| def allUniqueSums.{u_1} {α : Type u_1} [AddCommMonoid α] (A : Set α) : Set α
--|   `allUniqueSums A` is the set of elements in `α` that can be written as the sum of exactly one
--|   unordered pair of elements from `A`.
-- total

--| def HasNoUniqueRepresentation.{u_2} {α : Type u_2} [AddCommMonoid α] (A : Finset α) : Prop
--|   A set `A` has no unique representation in its sumset `A + A` if for every pair of elements
--|   `a₁, a₂ ∈ A`, there exist another pair of elements `b₁, b₂ ∈ A` such that `a₁ + a₂ = b₁ + b₂`
--|   and `{a₁, a₂} ≠ {b₁, b₂}`.
-- total

--| def IsSyndetic (A : Set ℕ) : Prop
--|   A set $A$ of natural numbers is said to have bounded gaps if there exists an integer $p$ such
--|   that $A ∩ [n, n + 1, ..., n + p]$ is nonempty for all $n$.
-- total

--| def IsSidon.{u_1} {α : Type u_1} [AddCommMonoid α] (A : Set α) : Prop
--|   A Sidon set is a set, such that such that all pairwise sums of elements are distinct apart
--|   from coincidences forced by the commutativity of addition.
-- total

--| def Set.IsMaximalSidonSetIn (A : Set ℕ) (N : ℕ) : Prop
--|   `IsMaximalSidonSetIn A N` means `A ⊆ {1, …, N}` is Sidon and cannot be extended within `{1, …,
--|   N}` while remaining Sidon.
-- total

--| def Finset.maxSidonSubsetCard.{u_1} {α : Type u_1} [AddCommMonoid α] (A : Finset α)
--|    [DecidableEq α] : ℕ
--|   The maximum size of a Sidon set in the supplied `Finset`.
-- `sup` over the Sidon subsets, which include `∅`.
-- total

--| def Finset.greedySidon.go (A : Finset ℕ) (hA : IsSidon ↑A) (m : ℕ) :
--|    { m' // m' ≥ m ∧ m' ∉ A ∧ IsSidon ↑(A ∪ {m'}) }
--|   Given a finite Sidon set `A` and a lower bound `m`, `go` finds the smallest number `m' ≥ m`
--|   such that `A ∪ {m'}` is Sidon. If `A` is empty then this returns the value `m`. Note that the
--|   lower bound is required to avoid `0` being a contender in some cases.
-- The value for empty `A` (`m`) is documented and is the honest least `m' ≥ m`.
-- total

--| def Finset.greedySidon.aux (n : ℕ) : { A // IsSidon ↑A } × ℕ
--|   Main search loop for generating the greedy Sidon sequence. The return value for step `n` is
--|   the finite set of numbers generated so far, a proof that it is Sidon, and the greatest element
--|   of the finite set at that point. This is initialised at `{1}`, then `greedySidon.go` is called
--|   iteratively using the lower bound `max + 1` to find the next smallest Sidon preserving number.
-- total

--| def Finset.greedySidon (n : ℕ) : ℕ
--|   `greedySidon` is the sequence obtained by the initial set $\{1\}$ and iteratively obtaining
--|   the next smallest integer that preserves the Sidon property of the set. This gives the
--|   sequence `1, 2, 4, 8, 13, 21, 31, ...`.
-- total

--| def Finset.greedySidonBelow (N : ℕ) : Finset ℕ
--|   The greedy Sidon set in `{1, …, N}`: starting from `∅`, iterate through `1, …, N` and include
--|   `x` if and only if `A ∪ {x}` remains Sidon. Alternatively, this is precisely the set of
--|   elements in the greedy Sidon sequence that are `≤ N`.
-- total

/-! ## Tags of operations not declared in this module -/
