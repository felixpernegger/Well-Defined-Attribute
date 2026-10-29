module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import all Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.AlgebraicGeometry.Scheme
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Height
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.IdealSheaf.Basic`

Mirror of `Mathlib.AlgebraicGeometry.IdealSheaf.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.IdealSheaf.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instPartialOrder.{u}
--|    {X : AlgebraicGeometry.Scheme} : PartialOrder X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instCompleteSemilatticeSup.{u}
--|    {X : AlgebraicGeometry.Scheme} : CompleteSemilatticeSup X.IdealSheafData

--| def AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals.{u} {X : AlgebraicGeometry.Scheme}
--|    (I : (U : ↑X.affineOpens) → Ideal ↑(X.presheaf.obj (Opposite.op ↑U))) :
--|    X.IdealSheafData
--|   The largest ideal sheaf contained in a family of ideals.
-- total

--| def AlgebraicGeometry.Scheme.IdealSheafData.gci.{u} {X : AlgebraicGeometry.Scheme} :
--|    GaloisCoinsertion AlgebraicGeometry.Scheme.IdealSheafData.ideal
--|      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
--|   The Galois coinsertion between ideal sheaves and arbitrary families of ideals.
-- total

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instOrderTop.{u}
--|    {X : AlgebraicGeometry.Scheme} : OrderTop X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instOrderBot.{u}
--|    {X : AlgebraicGeometry.Scheme} : OrderBot X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instSemilatticeInf.{u}
--|    {X : AlgebraicGeometry.Scheme} : SemilatticeInf X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instCompleteLattice.{u}
--|    {X : AlgebraicGeometry.Scheme} : CompleteLattice X.IdealSheafData

--| def AlgebraicGeometry.Scheme.IdealSheafData.support.{u} {X : AlgebraicGeometry.Scheme}
--|    (I : X.IdealSheafData) : TopologicalSpace.Closeds ↥X
--|   The support of an ideal sheaf. Also see `IdealSheafData.mem_support_iff_of_mem`.
-- total

--| def AlgebraicGeometry.Scheme.IdealSheafData.Simps.coe_support.{u}
--|    {X : AlgebraicGeometry.Scheme} (I : X.IdealSheafData) : Set ↥X
--|   Custom simps projection for `IdealSheafData`.
-- skip: custom simps projection

--| def AlgebraicGeometry.Scheme.IdealSheafData.mkOfMemSupportIff.{u}
--|    {X : AlgebraicGeometry.Scheme}
--|    (ideal : (U : ↑X.affineOpens) → Ideal ↑(X.presheaf.obj (Opposite.op ↑U)))
--|    (map_ideal_basicOpen :
--|      ∀ (U : ↑X.affineOpens) (f : ↑(X.presheaf.obj (Opposite.op ↑U))),
--|        Ideal.map (CommRingCat.Hom.hom (X.presheaf.map (CategoryTheory.homOfLE ⋯).op))
--|            (ideal U) =
--|          ideal (X.affineBasicOpen f))
--|    (supportSet : Set ↥X)
--|    (supportSet_inter :
--|      ∀ (U : ↑X.affineOpens), ∀ x ∈ ↑U, x ∈ supportSet ↔ x ∈ X.zeroLocus ↑(ideal U)) :
--|    X.IdealSheafData
--|   A useful constructor of `IdealSheafData` with the condition on `supportSet` being easier to
--|   check.
-- total

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instZero.{u} {X : AlgebraicGeometry.Scheme} :
--|    Zero X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instOne.{u} {X : AlgebraicGeometry.Scheme} :
--|    One X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instAdd.{u} {X : AlgebraicGeometry.Scheme} :
--|    Add X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instMul.{u} {X : AlgebraicGeometry.Scheme} :
--|    Mul X.IdealSheafData

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instPowNat.{u}
--|    {X : AlgebraicGeometry.Scheme} : Pow X.IdealSheafData ℕ

--| instance AlgebraicGeometry.Scheme.IdealSheafData.instIdemCommSemiring.{u}
--|    {X : AlgebraicGeometry.Scheme} : IdemCommSemiring X.IdealSheafData

--| def AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop.{u} {X : AlgebraicGeometry.Scheme}
--|    (I : Ideal ↑(X.presheaf.obj (Opposite.op ⊤))) : X.IdealSheafData
--|   The ideal sheaf induced by an ideal of the global sections.
-- total

--| def AlgebraicGeometry.Scheme.IdealSheafData.equivOfIsAffine.{u}
--|    {X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsAffine X] :
--|    X.IdealSheafData ≃+*o Ideal ↑(X.presheaf.obj (Opposite.op ⊤))
--|   Over affine schemes, ideal sheaves are in bijection with ideals of the global sections.
-- total

--| def AlgebraicGeometry.Scheme.IdealSheafData.radical.{u} {X : AlgebraicGeometry.Scheme}
--|    (I : X.IdealSheafData) : X.IdealSheafData
--|   The radical of an ideal sheaf.
-- total

--| def AlgebraicGeometry.Scheme.nilradical.{u} (X : AlgebraicGeometry.Scheme) :
--|    X.IdealSheafData
--|   The nilradical of a scheme.
-- total

--| def AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal.{u}
--|    {X : AlgebraicGeometry.Scheme} (Z : TopologicalSpace.Closeds ↥X) : X.IdealSheafData
--|   The vanishing ideal sheaf of a closed set, which is the largest ideal sheaf whose support is
--|   equal to it. The reduced induced scheme structure on the closed set is the quotient of this
--|   ideal.
-- total

--| def AlgebraicGeometry.Scheme.Hom.ker.{u} {X Y : AlgebraicGeometry.Scheme} (f : X.Hom Y) :
--|    Y.IdealSheafData
--|   The kernel of a morphism, defined as the largest (quasi-coherent) ideal sheaf contained in the
--|   component-wise kernel. This is usually only well-behaved when `f` is quasi-compact.
-- The largest quasi-coherent ideal sheaf in the kernel of `𝒪_Y → f_* 𝒪_X`: the ideal of the
-- scheme-theoretic image for any `f` (Stacks 01R6); "only well-behaved" for quasi-compact `f`
-- refers to the API (`support_ker`), not to a junk value. `⊤` for empty `X` is honest.
-- total

--| def AlgebraicGeometry.Scheme.kerFunctor.{u} (Y : AlgebraicGeometry.Scheme) :
--|    CategoryTheory.Functor (CategoryTheory.Over Y)ᵒᵖ Y.IdealSheafData
--|   The functor taking a morphism into `Y` to its kernel as an ideal sheaf on `Y`.
-- total

/-! ## Tags of operations not declared in this module -/
