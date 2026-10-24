import Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Roots`

Mirror of `Mathlib.Algebra.Polynomial.Roots` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Polynomial.Roots`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Polynomial.roots.{u} {R : Type u} [CommRing R] [IsDomain R] (p : Polynomial R) :
--|    Multiset R
--|   `roots p` noncomputably gives a multiset containing all the roots of `p`, including their
--|   multiplicities.
-- Every element is a root of the zero polynomial, but `roots 0 = ∅`.
declare_well_defined {R : Type*} [CommRing R] [IsDomain R] (p : Polynomial R) :
  Polynomial.roots p if p ≠ 0

--| def Polynomial.nthRoots.{u} {R : Type u} [CommRing R] [IsDomain R] (n : ℕ) (a : R) :
--|    Multiset R
--|   `nthRoots n a` noncomputably returns the solutions to `x ^ n = a`.
-- `nthRoots 0 1 = ∅` (the roots of the zero polynomial), though every `x` solves `x ^ 0 = 1`.
-- For `a ≠ 1`, `nthRoots 0 a = ∅` is honest.
declare_well_defined {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) (a : R) :
  Polynomial.nthRoots n a if n ≠ 0 ∨ a ≠ 1

--| def Polynomial.nthRootsFinset.{u_1} (n : ℕ) {R : Type u_1} (a : R) [CommRing R]
--|    [IsDomain R] : Finset R
--|   The multiset `nthRoots ↑n a` as a Finset. Previously `nthRootsFinset n` was defined to be
--|   `nthRoots n (1 : R)` as a Finset. That situation can be recovered by setting `a` to be `(1 :
--|   R)`
-- As `nthRoots`.
declare_well_defined {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) (a : R) :
  Polynomial.nthRootsFinset n a if n ≠ 0 ∨ a ≠ 1

--| abbrev Polynomial.aroots.{w, u_1} {T : Type w} [CommRing T] (p : Polynomial T) (S : Type u_1)
--|    [CommRing S] [IsDomain S] [Algebra T S] : Multiset S
--|   Given a polynomial `p` with coefficients in a ring `T` and a `T`-algebra `S`, `aroots p S` is
--|   the multiset of roots of `p` regarded as a polynomial over `S`.
-- As `roots`: junk when `p` maps to the zero polynomial over `S`.
declare_well_defined {T S : Type*} [CommRing T] [CommRing S] [IsDomain S] [Algebra T S]
    (p : Polynomial T) :
  Polynomial.aroots p S if p.map (algebraMap T S) ≠ 0

--| def Polynomial.rootSet.{w, u_1} {T : Type w} [CommRing T] (p : Polynomial T)
--|    (S : Type u_1) [CommRing S] [IsDomain S] [Algebra T S] : Set S
--|   The set of distinct roots of `p` in `S`.
--|
--|   If you have a non-separable polynomial, use `Polynomial.aroots` for the multiset where
--|   multiple roots have the appropriate multiplicity.
-- `aroots`: every element is a root of the zero polynomial, but the root set is `∅`.
declare_well_defined {T S : Type*} [CommRing T] [CommRing S] [IsDomain S] [Algebra T S]
    (p : Polynomial T) :
  Polynomial.rootSet p S if p.map (algebraMap T S) ≠ 0

--| instance Polynomial.rootSetFintype.{w, u_1} {T : Type w} [CommRing T] (p : Polynomial T)
--|    (S : Type u_1) [CommRing S] [IsDomain S] [Algebra T S] : Fintype ↑(p.rootSet S)

--| instance Polynomial.instMulActionElemRootSetOfSMulCommClass.{u, v, u_1} {R : Type u}
--|    {S : Type v} [CommRing R] [IsDomain R] [CommRing S] [Algebra S R] (G : Type u_1)
--|    [Monoid G] [MulSemiringAction G R] [SMulCommClass G S R] (f : Polynomial S) :
--|    MulAction G ↑(f.rootSet R)

/-! ## Tags of operations not declared in this module -/
