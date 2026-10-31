module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.DFinsupp.Defs
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Normed.Affine.Isometry`

Mirror of `Mathlib.Analysis.Normed.Affine.Isometry` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.Normed.Affine.Isometry`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def AffineIsometry.linearIsometry.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (f : P →ᵃⁱ[𝕜] P₂) : V →ₗᵢ[𝕜] V₂
--|   The underlying linear map of an affine isometry is in fact a linear isometry.
-- total

--| instance AffineIsometry.instFunLike.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1} {V : Type u_2}
--|    {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] : FunLike (P →ᵃⁱ[𝕜] P₂) P P₂

--| def LinearIsometry.toAffineIsometry.{u_1, u_2, u_5} {𝕜 : Type u_1} {V : Type u_2}
--|    {V₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] (f : V →ₗᵢ[𝕜] V₂) : V →ᵃⁱ[𝕜] V₂
--|   Reinterpret a linear isometry as an affine isometry.
-- total

--| def AffineIsometry.toContinuousAffineMap.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (f : P →ᵃⁱ[𝕜] P₂) : P →ᴬ[𝕜] P₂
--|   Interpret an affine isometry as a continuous affine map.
-- total

--| def AffineIsometry.id.{u_1, u_2, u_10} {𝕜 : Type u_1} {V : Type u_2} {P : Type u_10}
--|    [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] : P →ᵃⁱ[𝕜] P
--|   The identity affine isometry.
-- total

--| def AffineIsometry.comp.{u_1, u_2, u_5, u_6, u_10, u_11, u_12} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {V₃ : Type u_6} {P : Type u_10} {P₂ : Type u_11}
--|    {P₃ : Type u_12} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂]
--|    [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂]
--|    [SeminormedAddCommGroup V₃] [NormedSpace 𝕜 V₃] [PseudoMetricSpace P₃]
--|    [NormedAddTorsor V₃ P₃] (g : P₂ →ᵃⁱ[𝕜] P₃) (f : P →ᵃⁱ[𝕜] P₂) : P →ᵃⁱ[𝕜] P₃
--|   Composition of affine isometries.
-- total

--| instance AffineIsometry.instMonoid.{u_1, u_2, u_10} {𝕜 : Type u_1} {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] : Monoid (P →ᵃⁱ[𝕜] P)

--| def AffineSubspace.subtypeₐᵢ.{u_1, u_2, u_10} {𝕜 : Type u_1} {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] (s : AffineSubspace 𝕜 P) [Nonempty ↥s] :
--|    ↥s →ᵃⁱ[𝕜] P
--|   `AffineSubspace.subtype` as an `AffineIsometry`.
-- total

--| def AffineIsometryEquiv.linearIsometryEquiv.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P ≃ᵃⁱ[𝕜] P₂) : V ≃ₗᵢ[𝕜] V₂
--|   The underlying linear equiv of an affine isometry equiv is in fact a linear isometry equiv.
-- total

--| instance AffineIsometryEquiv.instEquivLike.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] : EquivLike (P ≃ᵃⁱ[𝕜] P₂) P P₂

--| def AffineIsometryEquiv.toAffineIsometry.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P ≃ᵃⁱ[𝕜] P₂) : P →ᵃⁱ[𝕜] P₂
--|   Reinterpret an `AffineIsometryEquiv` as an `AffineIsometry`.
-- total

--| def AffineIsometryEquiv.mk'.{u_1, u_3, u_5, u_8, u_11} {𝕜 : Type u_1} {V₁ : Type u_3}
--|    {V₂ : Type u_5} {P₁ : Type u_8} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [PseudoMetricSpace P₁]
--|    [NormedAddTorsor V₁ P₁] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P₁ → P₂) (e' : V₁ ≃ₗᵢ[𝕜] V₂)
--|    (p : P₁) (h : ∀ (p' : P₁), e p' = e' (p' -ᵥ p) +ᵥ e p) : P₁ ≃ᵃⁱ[𝕜] P₂
--|   Construct an affine isometry equivalence by verifying the relation between the map and its
--|   linear part at one base point. Namely, this function takes a map `e : P₁ → P₂`, a linear
--|   isometry equivalence `e' : V₁ ≃ᵢₗ[k] V₂`, and a point `p` such that for any other point `p'`
--|   we have `e p' = e' (p' -ᵥ p) +ᵥ e p`.
-- total

--| def LinearIsometryEquiv.toAffineIsometryEquiv.{u_1, u_2, u_5} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V]
--|    [NormedSpace 𝕜 V] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] (e : V ≃ₗᵢ[𝕜] V₂) :
--|    V ≃ᵃⁱ[𝕜] V₂
--|   Reinterpret a linear isometry equiv as an affine isometry equiv.
-- total

--| def AffineIsometryEquiv.toIsometryEquiv.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P ≃ᵃⁱ[𝕜] P₂) : P ≃ᵢ P₂
--|   Reinterpret an `AffineIsometryEquiv` as an `IsometryEquiv`.
-- total

--| def AffineIsometryEquiv.toHomeomorph.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P ≃ᵃⁱ[𝕜] P₂) : P ≃ₜ P₂
--|   Reinterpret an `AffineIsometryEquiv` as a `Homeomorph`.
-- total

--| def AffineIsometryEquiv.toContinuousAffineEquiv.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P ≃ᵃⁱ[𝕜] P₂) : P ≃ᴬ[𝕜] P₂
--|   Interpret a `AffineIsometryEquiv` as a `ContinuousAffineEquiv`.
-- total

--| instance AffineIsometryEquiv.instCoeContinuousAffineEquiv.{u_1, u_2, u_5, u_10, u_11}
--|    {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11}
--|    [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] : Coe (P ≃ᵃⁱ[𝕜] P₂) (P ≃ᴬ[𝕜] P₂)

--| def AffineIsometryEquiv.refl.{u_1, u_2, u_10} (𝕜 : Type u_1) {V : Type u_2}
--|    (P : Type u_10) [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] : P ≃ᵃⁱ[𝕜] P
--|   Identity map as an `AffineIsometryEquiv`.
-- total

--| def AffineIsometryEquiv.symm.{u_1, u_2, u_5, u_10, u_11} {𝕜 : Type u_1} {V : Type u_2}
--|    {V₂ : Type u_5} {P : Type u_10} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P]
--|    [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P ≃ᵃⁱ[𝕜] P₂) : P₂ ≃ᵃⁱ[𝕜] P
--|   The inverse `AffineIsometryEquiv`.
-- total

--| def AffineIsometryEquiv.trans.{u_1, u_2, u_5, u_6, u_10, u_11, u_12} {𝕜 : Type u_1}
--|    {V : Type u_2} {V₂ : Type u_5} {V₃ : Type u_6} {P : Type u_10} {P₂ : Type u_11}
--|    {P₃ : Type u_12} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂]
--|    [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂]
--|    [SeminormedAddCommGroup V₃] [NormedSpace 𝕜 V₃] [PseudoMetricSpace P₃]
--|    [NormedAddTorsor V₃ P₃] (e : P ≃ᵃⁱ[𝕜] P₂) (e' : P₂ ≃ᵃⁱ[𝕜] P₃) : P ≃ᵃⁱ[𝕜] P₃
--|   Composition of `AffineIsometryEquiv`s as an `AffineIsometryEquiv`.
-- total

--| instance AffineIsometryEquiv.instGroup.{u_1, u_2, u_10} {𝕜 : Type u_1} {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] : Group (P ≃ᵃⁱ[𝕜] P)

--| def AffineIsometryEquiv.ofTop.{u_1, u_2, u_10} {𝕜 : Type u_1} {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] (s₁ : AffineSubspace 𝕜 P) [Nonempty ↥s₁]
--|    (h : s₁ = ⊤) : ↥s₁ ≃ᵃⁱ[𝕜] P
--|   The identity equivalence of an affine subspace equal to `⊤` to the whole space.
-- total

--| def AffineIsometryEquiv.ofEq.{u_1, u_2, u_10} {𝕜 : Type u_1} {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] (s₁ s₂ : AffineSubspace 𝕜 P)
--|    [Nonempty ↥s₁] [Nonempty ↥s₂] (h : s₁ = s₂) : ↥s₁ ≃ᵃⁱ[𝕜] ↥s₂
--|   `AffineEquiv.ofEq` as an `AffineIsometryEquiv`.
-- total

--| def AffineIsometryEquiv.vaddConst.{u_1, u_2, u_10} (𝕜 : Type u_1) {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] (p : P) : V ≃ᵃⁱ[𝕜] P
--|   The map `v ↦ v +ᵥ p` as an affine isometric equivalence between `V` and `P`.
-- total

--| def AffineIsometryEquiv.constVSub.{u_1, u_2, u_10} (𝕜 : Type u_1) {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] (p : P) : P ≃ᵃⁱ[𝕜] V
--|   `p' ↦ p -ᵥ p'` as an affine isometric equivalence.
-- total

--| def AffineIsometryEquiv.constVAdd.{u_1, u_2, u_10} (𝕜 : Type u_1) {V : Type u_2}
--|    (P : Type u_10) [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] (v : V) : P ≃ᵃⁱ[𝕜] P
--|   Translation by `v` (that is, the map `p ↦ v +ᵥ p`) as an affine isometric automorphism of `P`.
-- total

--| def AffineIsometryEquiv.pointReflection.{u_1, u_2, u_10} (𝕜 : Type u_1) {V : Type u_2}
--|    {P : Type u_10} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
--|    [PseudoMetricSpace P] [NormedAddTorsor V P] (x : P) : P ≃ᵃⁱ[𝕜] P
--|   Point reflection in `x` as an affine isometric automorphism.
-- total

--| def AffineSubspace.equivMapOfInjective.{u_1, u_3, u_5, u_8, u_11} {𝕜 : Type u_1}
--|    {V₁ : Type u_3} {V₂ : Type u_5} {P₁ : Type u_8} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [PseudoMetricSpace P₁]
--|    [NormedAddTorsor V₁ P₁] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (E : AffineSubspace 𝕜 P₁)
--|    [Nonempty ↥E] (φ : P₁ →ᵃ[𝕜] P₂) (hφ : Function.Injective ⇑φ) :
--|    ↥E ≃ᵃ[𝕜] ↥(AffineSubspace.map φ E)
--|   An affine subspace is isomorphic to its image under an injective affine map. This is the
--|   affine version of `Submodule.equivMapOfInjective`.
-- total

--| def AffineSubspace.isometryEquivMap.{u_1, u_4, u_5, u_9, u_11} {𝕜 : Type u_1}
--|    {V₁' : Type u_4} {V₂ : Type u_5} {P₁' : Type u_9} {P₂ : Type u_11} [NormedField 𝕜]
--|    [SeminormedAddCommGroup V₁'] [NormedSpace 𝕜 V₁'] [MetricSpace P₁']
--|    [NormedAddTorsor V₁' P₁'] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
--|    [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] (φ : P₁' →ᵃⁱ[𝕜] P₂)
--|    (E : AffineSubspace 𝕜 P₁') [Nonempty ↥E] :
--|    ↥E ≃ᵃⁱ[𝕜] ↥(AffineSubspace.map φ.toAffineMap E)
--|   Restricts an affine isometry to an affine isometry equivalence between a nonempty affine
--|   subspace `E` and its image.
--|
--|   This is an isometry version of `AffineSubspace.equivMap`, having a stronger premise and a
--|   stronger conclusion.
-- total

/-! ## Tags of operations not declared in this module -/
