import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
import WellDefinedMathlib.Mathlib.Data.Finset.Prod
import WellDefinedMathlib.Mathlib.Data.Fintype.Card
import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs`

Mirror of `Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def vectorSpan.{u_1, u_2, u_3} (k : Type u_1) {V : Type u_2} {P : Type u_3} [Ring k]
--|    [AddCommGroup V] [Module k V] [AddTorsor V P] (s : Set P) : Submodule k V
--|   The submodule spanning the differences of a (possibly empty) set of points.
-- total

--| def spanPoints.{u_1, u_2, u_3} (k : Type u_1) {V : Type u_2} {P : Type u_3} [Ring k]
--|    [AddCommGroup V] [Module k V] [AddTorsor V P] (s : Set P) : Set P
--|   The points in the affine span of a (possibly empty) set of points. Use `affineSpan` instead to
--|   get an `AffineSubspace k P`.
-- total

--| instance AffineSubspace.instSetLike.{u_1, u_2, u_3} {k : Type u_1} {V : Type u_2}
--|    {P : Type u_3} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] :
--|    SetLike (AffineSubspace k P) P

--| instance AffineSubspace.instPartialOrder.{u_1, u_2, u_3} {k : Type u_1} {V : Type u_2}
--|    {P : Type u_3} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] :
--|    PartialOrder (AffineSubspace k P)

--| instance AffineSubspace.instSingleton.{u_1, u_2, u_3} {k : Type u_1} {V : Type u_2}
--|    {P : Type u_3} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] :
--|    Singleton P (AffineSubspace k P)

--| def Submodule.toAffineSubspace.{u_1, u_2} {k : Type u_1} {V : Type u_2} [Ring k]
--|    [AddCommGroup V] [Module k V] (p : Submodule k V) : AffineSubspace k V
--|   Reinterprets `p : Submodule k V` as an `AffineSubspace k V`.
-- total

--| instance Submodule.instCoeAffineSubspace.{u_1, u_2} {k : Type u_1} {V : Type u_2} [Ring k]
--|    [AddCommGroup V] [Module k V] : Coe (Submodule k V) (AffineSubspace k V)

--| def AffineSubspace.direction.{u_1, u_2, u_3} {k : Type u_1} {V : Type u_2} {P : Type u_3}
--|    [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] (s : AffineSubspace k P) :
--|    Submodule k V
--|   The direction of an affine subspace is the submodule spanned by the pairwise differences of
--|   points.  (Except in the case of an empty affine subspace, where the direction is the zero
--|   submodule, every vector in the direction is the difference of two points in the affine
--|   subspace.)
--|
--|   This can also be used to reinterpret an affine subspace that contains zero as a submodule, see
--|   `direction_eq_self_iff_zero_mem`.
-- `⊥` for the empty subspace, as documented: the span of no differences (as
-- `vectorSpan ∅ = ⊥`).
-- total

--| def AffineSubspace.directionOfNonempty.{u_1, u_2, u_3} {k : Type u_1} {V : Type u_2}
--|    {P : Type u_3} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
--|    {s : AffineSubspace k P} (h : (↑s).Nonempty) : Submodule k V
--|   Alternative definition of the direction when the affine subspace is nonempty. This is defined
--|   so that the order on submodules (as used in the definition of `Submodule.span`) can be used in
--|   the proof of `coe_direction_eq_vsub_set`, and is not intended to be used beyond that proof.
-- total

--| def AffineSubspace.mk'.{u_1, u_2, u_3} {k : Type u_1} {V : Type u_2} {P : Type u_3}
--|    [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] (p : P)
--|    (direction : Submodule k V) : AffineSubspace k P
--|   Construct an affine subspace from a point and a direction.
-- total

--| def affineSpan.{u_1, u_2, u_3} (k : Type u_1) {V : Type u_2} {P : Type u_3} [Ring k]
--|    [AddCommGroup V] [Module k V] [AddTorsor V P] (s : Set P) : AffineSubspace k P
--|   The affine span of a set of points is the smallest affine subspace containing those points.
--|   (Actually defined here in terms of spans in modules.)
-- total

--| instance AffineSubspace.instCompleteLattice.{u_1, u_2, u_3} {k : Type u_1} {V : Type u_2}
--|    {P : Type u_3} [Ring k] [AddCommGroup V] [Module k V] [S : AddTorsor V P] :
--|    CompleteLattice (AffineSubspace k P)

--| def AffineSubspace.gi.{u_1, u_2, u_3} (k : Type u_1) (V : Type u_2) (P : Type u_3)
--|    [Ring k] [AddCommGroup V] [Module k V] [S : AddTorsor V P] :
--|    GaloisInsertion (affineSpan k) SetLike.coe
--|   The Galois insertion formed by `affineSpan` and coercion back to a set.
-- total

/-! ## Tags of operations not declared in this module -/
