module

public import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import all Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet`

Mirror of `Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev Associates.FactorSet.{u} (α : Type u) [CommMonoidWithZero α] : Type u
--|   `FactorSet α` representation elements of unique factorization domain as multisets. `Multiset
--|   α` produced by `normalizedFactors` are only unique up to associated elements, while the
--|   multisets in `FactorSet α` are unique by equality and restricted to irreducible elements. This
--|   gives us a representation of each element as a unique multisets (or the added ⊤ for 0), which
--|   has a complete lattice structure. Infimum is the greatest common divisor and supremum is the
--|   least common multiple.
-- total

--| def Associates.FactorSet.prod.{u_1} {α : Type u_1} [CommMonoidWithZero α] :
--|    Associates.FactorSet α → Associates α
--|   Evaluates the product of a `FactorSet` to be the product of the corresponding multiset, or `0`
--|   if there is none.
-- `⊤ ↦ 0` is documented: `⊤` is the factor set of `0`.
-- total

--| def Associates.bcount.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [DecidableEq (Associates α)] (p : { a // Irreducible a }) :
--|    Associates.FactorSet α → ℕ
--|   `bcount p s` is the multiplicity of `p` in the FactorSet `s` (with bundled `p`).
-- `bcount p ⊤ = 0` is undocumented: `⊤` is the factor set of `0`, where `p` has infinite
-- multiplicity.
declare_well_defined {α : Type*} [CommMonoidWithZero α] [DecidableEq (Associates α)]
    (p : {a : Associates α // Irreducible a}) (s : Associates.FactorSet α) :
  Associates.bcount p s if s ≠ ⊤

--| def Associates.count.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [DecidableEq (Associates α)] [(p : Associates α) → Decidable (Irreducible p)]
--|    (p : Associates α) : Associates.FactorSet α → ℕ
--|   `count p s` is the multiplicity of the irreducible `p` in the FactorSet `s`.
--|
--|   If `p` is not irreducible, `count p s` is defined to be `0`.
-- Questionable: the docstring documents `count p s = 0` for reducible `p`, which
-- is not a multiplicity (e.g. units divide with infinite multiplicity); `count p ⊤ = 0` (the
-- factor set of `0`) is undocumented junk, as for `bcount`.
declare_well_defined {α : Type*} [CommMonoidWithZero α] [DecidableEq (Associates α)]
    [∀ p : Associates α, Decidable (Irreducible p)] (p : Associates α)
    (s : Associates.FactorSet α) :
  Associates.count p s if [Irreducible p, s ≠ ⊤]

--| def Associates.BfactorSetMem.{u_1} {α : Type u_1} [CommMonoidWithZero α] :
--|    { a // Irreducible a } → Associates.FactorSet α → Prop
--|   membership in a FactorSet (bundled version)
-- total

--| def Associates.FactorSetMem.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    (s : Associates.FactorSet α) (p : Associates α) : Prop
--|   `FactorSetMem p s` is the predicate that the irreducible `p` is a member of `s : FactorSet α`.
--|
--|   If `p` is not irreducible, `p` is not a member of any `FactorSet`.
-- total

--| instance Associates.instMembershipFactorSet.{u_1} {α : Type u_1} [CommMonoidWithZero α] :
--|    Membership (Associates α) (Associates.FactorSet α)

--| def Associates.factors'.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [UniqueFactorizationMonoid α] (a : α) : Multiset { a // Irreducible a }
--|   This returns the multiset of irreducible factors as a `FactorSet`, a multiset of irreducible
--|   associates `WithTop`.
-- `factors' 0 = 0` (via `UniqueFactorizationMonoid.factors 0 = 0`), undocumented: `0` has no
-- factorization (`Associates.factors` represents it by `⊤`).
declare_well_defined {α : Type*} [CommMonoidWithZero α] [UniqueFactorizationMonoid α] (a : α) :
  Associates.factors' a if a ≠ 0

--| def Associates.factors.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [UniqueFactorizationMonoid α] (a : Associates α) : Associates.FactorSet α
--|   This returns the multiset of irreducible factors of an associate as a `FactorSet`, a multiset
--|   of irreducible associates `WithTop`.
-- `factors 0 = ⊤` is the documented representation of `0`.
-- total

--| instance Associates.instMax.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [UniqueFactorizationMonoid α] : Max (Associates α)

--| instance Associates.instMin.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [UniqueFactorizationMonoid α] : Min (Associates α)

--| instance Associates.instLattice.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [UniqueFactorizationMonoid α] : Lattice (Associates α)

/-! ## Tags of operations not declared in this module -/
