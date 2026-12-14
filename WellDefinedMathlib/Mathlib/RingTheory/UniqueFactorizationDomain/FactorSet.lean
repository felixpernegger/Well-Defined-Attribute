module

public import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet`

The tags that can first be stated in `Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

--| def Associates.factors'.{u_1} {α : Type u_1} [CommMonoidWithZero α]
--|    [UniqueFactorizationMonoid α] (a : α) : Multiset { a // Irreducible a }
--|   This returns the multiset of irreducible factors as a `FactorSet`, a multiset of irreducible
--|   associates `WithTop`.
-- `factors' 0 = 0` (via `UniqueFactorizationMonoid.factors 0 = 0`), undocumented: `0` has no
-- factorization (`Associates.factors` represents it by `⊤`).
declare_well_defined {α : Type*} [CommMonoidWithZero α] [UniqueFactorizationMonoid α] (a : α) :
  Associates.factors' a if a ≠ 0

/-! ## Tags of operations not declared in this module -/
