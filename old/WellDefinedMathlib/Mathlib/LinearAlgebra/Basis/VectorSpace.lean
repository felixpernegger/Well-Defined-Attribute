import Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Basis.VectorSpace`

Mirror of `Mathlib.LinearAlgebra.Basis.VectorSpace` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Basis.VectorSpace`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Module.Basis.extend.{u_3, u_4} {K : Type u_3} {V : Type u_4} [DivisionRing K]
--|    [AddCommGroup V] [Module K V] {s : Set V} (hs : LinearIndepOn K id s) :
--|    Module.Basis (↑(hs.extend ⋯)) K V
--|   If `s` is a linear independent set of vectors, we can extend it to a basis.
-- total

--| def Module.Basis.sumExtendIndex.{u_1, u_3, u_4} {ι : Type u_1} {K : Type u_3}
--|    {V : Type u_4} [DivisionRing K] [AddCommGroup V] [Module K V] {v : ι → V}
--|    (hs : LinearIndependent K v) : Set V
--|   Auxiliary definition: the index for the new basis vectors in `Basis.sumExtend`.
--|
--|   The specific value of this definition should be considered an implementation detail.
-- skip: auxiliary index of `Module.Basis.sumExtend` (documented implementation detail)

--| def Module.Basis.sumExtend.{u_1, u_3, u_4} {ι : Type u_1} {K : Type u_3} {V : Type u_4}
--|    [DivisionRing K] [AddCommGroup V] [Module K V] {v : ι → V}
--|    (hs : LinearIndependent K v) :
--|    Module.Basis (ι ⊕ ↑(Module.Basis.sumExtendIndex hs)) K V
--|   If `v` is a linear independent family of vectors, extend it to a basis indexed by a sum type.
-- total

--| def Module.Basis.extendLe.{u_3, u_4} {K : Type u_3} {V : Type u_4} [DivisionRing K]
--|    [AddCommGroup V] [Module K V] {s t : Set V} (hs : LinearIndepOn K id s)
--|    (hst : s ⊆ t) (ht : ⊤ ≤ Submodule.span K t) : Module.Basis (↑(hs.extend hst)) K V
--|   If `s` is a family of linearly independent vectors contained in a set `t` spanning `V`, then
--|   one can get a basis of `V` containing `s` and contained in `t`.
-- total

--| def Module.Basis.ofSpan.{u_3, u_4} {K : Type u_3} {V : Type u_4} [DivisionRing K]
--|    [AddCommGroup V] [Module K V] {s : Set V} (hs : ⊤ ≤ Submodule.span K s) :
--|    Module.Basis (↑(⋯.extend ⋯)) K V
--|   If a set `s` spans the space, this is a basis contained in `s`.
-- total

--| def Module.Basis.ofVectorSpaceIndex.{u_3, u_4} (K : Type u_3) (V : Type u_4)
--|    [DivisionRing K] [AddCommGroup V] [Module K V] : Set V
--|   A set used to index `Basis.ofVectorSpace`.
-- total

--| def Module.Basis.ofVectorSpace.{u_3, u_4} (K : Type u_3) (V : Type u_4) [DivisionRing K]
--|    [AddCommGroup V] [Module K V] :
--|    Module.Basis (↑(Module.Basis.ofVectorSpaceIndex K V)) K V
--|   Each vector space has a basis.
-- total

--| def LinearMap.leftInverse.{u_3, u_4, u_5} {K : Type u_3} {V : Type u_4} {V' : Type u_5}
--|    [DivisionRing K] [AddCommGroup V] [AddCommGroup V'] [Module K V] [Module K V']
--|    (f : V →ₗ[K] V') : V' →ₗ[K] V
--|   The left inverse of `f : E →ₗ[𝕜] F`.
--|
--|   If `f` is not injective, then we use the junk value `0`.
declare_well_defined {K V V' : Type*} [DivisionRing K] [AddCommGroup V] [AddCommGroup V']
    [Module K V] [Module K V'] (f : V →ₗ[K] V') :
    f.leftInverse if Function.Injective f

/-! ## Tags of operations not declared in this module -/
