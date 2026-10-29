module

public import Mathlib.Topology.FiberBundle.Trivialization
import all Mathlib.Topology.FiberBundle.Trivialization
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.Topology.FiberBundle.Trivialization`

Mirror of `Mathlib.Topology.FiberBundle.Trivialization` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Topology.FiberBundle.Trivialization`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Bundle.Pretrivialization.toFun'.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    (e : Bundle.Pretrivialization F proj) : Z → B × F
--|   Coercion of a pretrivialization to a function. We don't use `e.toFun` in the `CoeFun` instance
--|   because it is actually `e.toPartialEquiv.toFun`, so `simp` will apply lemmas about
--|   `toPartialEquiv`. While we may want to switch to this behavior later, doing it mid-port will
--|   break a lot of proofs.
-- Tags the coercion `⇑e` (`@[coe] toFun'`); `proj z ∈ e.baseSet` is `z ∈ e.source`.
declare_well_defined {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
    (e : Bundle.Pretrivialization F proj) (z : Z) :
    Bundle.Pretrivialization.toFun' e z if proj z ∈ e.baseSet

--| instance Bundle.Pretrivialization.instCoeFunForallProd.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} : CoeFun (Bundle.Pretrivialization F proj) fun x ↦ Z → B × F

--| def Bundle.Pretrivialization.setSymm.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    (e : Bundle.Pretrivialization F proj) : ↑e.target → Z
--|   Composition of inverse and coercion from the subtype of the target.
-- total

--| def Bundle.Pretrivialization.symm.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
--|    {E : B → Type u_3} [TopologicalSpace B] [TopologicalSpace F]
--|    [∀ (x : B), Nonempty (E x)] (e : Bundle.Pretrivialization F Bundle.TotalSpace.proj)
--|    (b : B) (y : F) : E b
--|   A fiberwise inverse to `e`. This is the function `F → E b` that induces a local inverse `B × F
--|   → TotalSpace F E` of `e` on `e.baseSet`. Outside of `e.baseSet` it takes on arbitrarily chosen
--|   junk values.
declare_well_defined {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
    [∀ x, Nonempty (E x)]
    (e : Bundle.Pretrivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    (b : B) (y : F) :
    Bundle.Pretrivialization.symm e b y if b ∈ e.baseSet

--| def Bundle.Pretrivialization.restrictPreimage'.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} (e : Bundle.Pretrivialization F proj) (s : Set B)
--|    [Nonempty (↑s → F → ↑(proj ⁻¹' s))] :
--|    Bundle.Pretrivialization F (s.restrictPreimage proj)
--|   The restriction of a pretrivialization to a subset of the base.
-- total

--| def Bundle.Pretrivialization.restrictPreimage.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} (e : Bundle.Pretrivialization F proj) {s : Set B}
--|    (hs : (s ∩ e.baseSet).Nonempty) :
--|    Bundle.Pretrivialization F (s.restrictPreimage proj)
--|   The restriction of a pretrivialization to a set with nonempty intersection with the base set.
-- total

--| def Bundle.Pretrivialization.domExtend.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B} {s : Set B}
--|    (e : Bundle.Pretrivialization F fun z ↦ proj ↑z) [Nonempty (Z → F)] :
--|    Bundle.Pretrivialization F proj
--|   Extend the total space of a pretrivialization from the preimage of a set to the whole space.
-- total

--| def Bundle.Pretrivialization.codExtend'.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {s : Set B} (hs : IsOpen s)
--|    {proj : Z → ↑s} (e : Bundle.Pretrivialization F proj) [Nonempty (B → F → Z)] :
--|    Bundle.Pretrivialization F (Subtype.val ∘ proj)
--|   Extend the base of a pretrivialization from a set to the whole space.
-- total

--| def Bundle.Pretrivialization.codExtend.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {s : Set B} (hs : IsOpen s)
--|    (nonempty : s.Nonempty) {proj : Z → ↑s} (e : Bundle.Pretrivialization F proj) :
--|    Bundle.Pretrivialization F (Subtype.val ∘ proj)
--|   Extend the base of a pretrivialization from a nonempty set to the whole space.
-- total

--| def Bundle.Trivialization.toFun'.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e : Bundle.Trivialization F proj) : Z → B × F
--|   Coercion of a trivialization to a function. We don't use `e.toFun` in the `CoeFun` instance
--|   because it is actually `e.toPartialEquiv.toFun`, so `simp` will apply lemmas about
--|   `toPartialEquiv`. While we may want to switch to this behavior later, doing it mid-port will
--|   break a lot of proofs.
-- Tags the coercion `⇑e` (`@[coe] toFun'`); `proj z ∈ e.baseSet` is `z ∈ e.source`.
declare_well_defined {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
    [TopologicalSpace Z] (e : Bundle.Trivialization F proj) (z : Z) :
    Bundle.Trivialization.toFun' e z if proj z ∈ e.baseSet

--| def Bundle.Trivialization.toPretrivialization.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] (e : Bundle.Trivialization F proj) :
--|    Bundle.Pretrivialization F proj
--|   Natural identification as a `Pretrivialization`.
-- total

--| instance Bundle.Trivialization.instCoeFunForallProd.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] :
--|    CoeFun (Bundle.Trivialization F proj) fun x ↦ Z → B × F

--| instance Bundle.Trivialization.instCoePretrivialization.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] :
--|    Coe (Bundle.Trivialization F proj) (Bundle.Pretrivialization F proj)

--| def Bundle.Trivialization.Simps.apply.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
--|    (proj : Z → B) (e : Bundle.Trivialization F proj) : Z → B × F
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def Bundle.Trivialization.Simps.symm_apply.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
--|    (proj : Z → B) (e : Bundle.Trivialization F proj) : B × F → Z
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def Bundle.Trivialization.preimageHomeomorph.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e : Bundle.Trivialization F proj) {s : Set B}
--|    (hb : s ⊆ e.baseSet) : ↑(proj ⁻¹' s) ≃ₜ ↑s × F
--|   The preimage of a subset of the base set is homeomorphic to the product with the fiber.
-- total

--| def Bundle.Trivialization.preimageHomeomorph_symm_apply.aux.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] (e : Bundle.Trivialization F proj) {s : Set B}
--|    (hb : s ⊆ e.baseSet) : ↑s × F ≃ₜ ↑(proj ⁻¹' s)
--|   Auxiliary definition to avoid looping in `dsimp` with
--|   `Bundle.Trivialization.preimageHomeomorph_symm_apply`.
-- skip: auxiliary definition for `dsimp` (implementation detail)

--| def Bundle.Trivialization.sourceHomeomorphBaseSetProd.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] (e : Bundle.Trivialization F proj) :
--|    ↑e.source ≃ₜ ↑e.baseSet × F
--|   The source is homeomorphic to the product of the base set with the fiber.
-- total

--| def Bundle.Trivialization.sourceHomeomorphBaseSetProd_symm_apply.aux.{u_1, u_2, u_4}
--|    {B : Type u_1} {F : Type u_2} {Z : Type u_4} [TopologicalSpace B]
--|    [TopologicalSpace F] {proj : Z → B} [TopologicalSpace Z]
--|    (e : Bundle.Trivialization F proj) : ↑e.baseSet × F ≃ₜ ↑e.source
--|   Auxiliary definition to avoid looping in `dsimp` with
--|   `Bundle.Trivialization.sourceHomeomorphBaseSetProd_symm_apply`.
-- skip: auxiliary definition for `dsimp` (implementation detail)

--| def Bundle.Trivialization.preimageSingletonHomeomorph.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] (e : Bundle.Trivialization F proj) {b : B}
--|    (hb : b ∈ e.baseSet) : ↑(proj ⁻¹' {b}) ≃ₜ F
--|   Each fiber of a trivialization is homeomorphic to the specified fiber.
-- total

--| def Bundle.Trivialization.compHomeomorph.{u_1, u_2, u_4, u_5} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] (e : Bundle.Trivialization F proj)
--|    {Z' : Type u_5} [TopologicalSpace Z'] (h : Z' ≃ₜ Z) :
--|    Bundle.Trivialization F (proj ∘ ⇑h)
--|   Pre-composition of a `Bundle.Trivialization` and a `Homeomorph`.
-- total

--| def Bundle.Trivialization.homeomorphComp.{u_1, u_2, u_4, u_5} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] (e : Bundle.Trivialization F proj)
--|    {B' : Type u_5} [TopologicalSpace B'] (h : B ≃ₜ B') :
--|    Bundle.Trivialization F (⇑h ∘ proj)
--|   Post-composition of a `Bundle.Trivialization` and a `Homeomorph`.
-- total

--| def Bundle.Trivialization.symm.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
--|    {E : B → Type u_3} [TopologicalSpace B] [TopologicalSpace F]
--|    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ (x : B), Nonempty (E x)]
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj) (b : B) (y : F) : E b
--|   A fiberwise inverse to `e'`. The function `F → E x` that induces a local inverse `B × F →
--|   TotalSpace F E` of `e'` on `e'.baseSet`. It takes on junk values chosen using
--|   `Classical.arbitrary` outside `e'.baseSet`.
declare_well_defined {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ x, Nonempty (E x)]
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    (b : B) (y : F) :
    Bundle.Trivialization.symm e b y if b ∈ e.baseSet by
  · exact h_wd

--| def Bundle.Trivialization.transFiberHomeomorph.{u_1, u_2, u_4, u_5} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] {F' : Type u_5} [TopologicalSpace F']
--|    (e : Bundle.Trivialization F proj) (h : F ≃ₜ F') : Bundle.Trivialization F' proj
--|   If `e` is a `Trivialization` of `proj : Z → B` with fiber `F` and `h` is a homeomorphism `F ≃ₜ
--|   F'`, then `e.trans_fiber_homeomorph h` is the trivialization of `proj` with the fiber `F'`
--|   that sends `p : Z` to `((e p).1, h (e p).2)`.
-- total

--| def Bundle.Trivialization.coordChange.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e₁ e₂ : Bundle.Trivialization F proj) (b : B) (x : F) : F
--|   Coordinate transformation in the fiber induced by a pair of bundle trivializations. See also
--|   `Bundle.Trivialization.coordChangeHomeomorph` for a version bundled as `F ≃ₜ F`.
-- Uses `e₁.symm` and `e₂` outside their domains unless `b` is in both base sets (as
-- `coordChangeL`; see `mk_coordChange`).
declare_well_defined {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F]
    {proj : Z → B}
    [TopologicalSpace Z] (e₁ e₂ : Bundle.Trivialization F proj) (b : B) (x : F) :
  e₁.coordChange e₂ b x if [b ∈ e₁.baseSet, b ∈ e₂.baseSet] by
  · exact e₁.mem_target.2 h_wd_1
  · rw [e₁.proj_symm_apply' h_wd_1]
    exact h_wd_2

--| def Bundle.Trivialization.coordChangeHomeomorph.{u_1, u_2, u_4} {B : Type u_1}
--|    {F : Type u_2} {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F]
--|    {proj : Z → B} [TopologicalSpace Z] (e₁ e₂ : Bundle.Trivialization F proj) {b : B}
--|    (h₁ : b ∈ e₁.baseSet) (h₂ : b ∈ e₂.baseSet) : F ≃ₜ F
--|   Coordinate transformation in the fiber induced by a pair of bundle trivializations, as a
--|   homeomorphism.
-- total

--| def Bundle.Trivialization.restrOpen.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e : Bundle.Trivialization F proj) (s : Set B)
--|    (hs : IsOpen s) : Bundle.Trivialization F proj
--|   Restrict a `Trivialization` to an open set in the base.
-- total

--| def Bundle.Trivialization.restrictPreimage'.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e : Bundle.Trivialization F proj) (s : Set B)
--|    [Nonempty (↑s → F → ↑(proj ⁻¹' s))] :
--|    Bundle.Trivialization F (s.restrictPreimage proj)
--|   The restriction of a trivialization to a subset of the base.
-- total

--| def Bundle.Trivialization.restrictPreimage.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e : Bundle.Trivialization F proj) {s : Set B}
--|    (hs : (s ∩ e.baseSet).Nonempty) : Bundle.Trivialization F (s.restrictPreimage proj)
--|   The restriction of a trivialization to a set with nonempty intersection with the base set.
-- total

--| def Bundle.Trivialization.domExtend.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] {s : Set B} (hps : IsOpen (proj ⁻¹' s))
--|    (e : Bundle.Trivialization F fun z ↦ proj ↑z) [Nonempty (Z → F)] :
--|    Bundle.Trivialization F proj
--|   Extend the total space of a trivialization from the preimage of a set to the whole space.
-- total

--| def Bundle.Trivialization.codExtend'.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
--|    {s : Set B} (hs : IsOpen s) {proj : Z → ↑s} (e : Bundle.Trivialization F proj)
--|    [Nonempty (B → F → Z)] : Bundle.Trivialization F (Subtype.val ∘ proj)
--|   Extend the base of a trivialization from a set to the whole space.
-- total

--| def Bundle.Trivialization.codExtend.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
--|    {s : Set B} (hs : IsOpen s) (nonempty : s.Nonempty) {proj : Z → ↑s}
--|    (e : Bundle.Trivialization F proj) : Bundle.Trivialization F (Subtype.val ∘ proj)
--|   Extend the base of a pretrivialization from a nonempty set to the whole space.
-- total

--| def Bundle.Trivialization.piecewise.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e e' : Bundle.Trivialization F proj) (s : Set B)
--|    (Hs : e.baseSet ∩ frontier s = e'.baseSet ∩ frontier s)
--|    (Heq : Set.EqOn (↑e) (↑e') (proj ⁻¹' (e.baseSet ∩ frontier s))) :
--|    Bundle.Trivialization F proj
--|   Given two bundle trivializations `e`, `e'` of `proj : Z → B` and a set `s : Set B` such that
--|   the base sets of `e` and `e'` intersect `frontier s` on the same set and `e p = e' p` whenever
--|   `proj p ∈ e.baseSet ∩ frontier s`, `e.piecewise e' s Hs Heq` is the bundle trivialization over
--|   `Set.ite s e.baseSet e'.baseSet` that is equal to `e` on `proj ⁻¹ s` and is equal to `e'`
--|   otherwise.
-- total

--| def Bundle.Trivialization.piecewiseLeOfEq.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] [LinearOrder B] [OrderTopology B]
--|    (e e' : Bundle.Trivialization F proj) (a : B) (He : a ∈ e.baseSet)
--|    (He' : a ∈ e'.baseSet) (Heq : ∀ (p : Z), proj p = a → ↑e p = ↑e' p) :
--|    Bundle.Trivialization F proj
--|   Given two bundle trivializations `e`, `e'` of a topological fiber bundle `proj : Z → B` over a
--|   linearly ordered base `B` and a point `a ∈ e.baseSet ∩ e'.baseSet` such that `e` equals `e'`
--|   on `proj ⁻¹' {a}`, `e.piecewise_le_of_eq e' a He He' Heq` is the bundle trivialization over
--|   `Set.ite (Iic a) e.baseSet e'.baseSet` that is equal to `e` on points `p` such that `proj p ≤
--|   a` and is equal to `e'` otherwise.
-- total

--| def Bundle.Trivialization.piecewiseLe.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] [LinearOrder B] [OrderTopology B]
--|    (e e' : Bundle.Trivialization F proj) (a : B) (He : a ∈ e.baseSet)
--|    (He' : a ∈ e'.baseSet) : Bundle.Trivialization F proj
--|   Given two bundle trivializations `e`, `e'` of a topological fiber bundle `proj : Z → B` over a
--|   linearly ordered base `B` and a point `a ∈ e.baseSet ∩ e'.baseSet`, `e.piecewise_le e' a He
--|   He'` is the bundle trivialization over `Set.ite (Iic a) e.baseSet e'.baseSet` that is equal to
--|   `e` on points `p` such that `proj p ≤ a` and is equal to `((e' p).1, h (e' p).2)` otherwise,
--|   where `h = e'.coord_change_homeomorph e _ _` is the homeomorphism of the fiber such that `h
--|   (e' p).2 = (e p).2` whenever `e p = a`.
-- total

--| def Bundle.Trivialization.disjointUnion.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (e e' : Bundle.Trivialization F proj)
--|    (H : Disjoint e.baseSet e'.baseSet) : Bundle.Trivialization F proj
--|   Given two bundle trivializations `e`, `e'` over disjoint sets, `e.disjoint_union e' H` is the
--|   bundle trivialization over the union of the base sets that agrees with `e` and `e'` over their
--|   base sets.
-- total

--| def Bundle.Trivialization.lift.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (T : Bundle.Trivialization F proj) (z : Z) (b : B) : Z
--|   The local lifting through a Trivialization `T` from the base to the leaf containing `z`.
-- `T.invFun (b, (T z).2)`: junk unless `z ∈ T.source` and `b ∈ T.baseSet` (`liftCM`).
declare_well_defined {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
    [TopologicalSpace Z] (T : Bundle.Trivialization F proj) (z : Z) (b : B) :
  T.lift z b if [proj z ∈ T.baseSet, b ∈ T.baseSet]

--| def Bundle.Trivialization.liftCM.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (T : Bundle.Trivialization F proj) :
--|    C(↑T.source × ↑T.baseSet, ↑T.source)
--|   The restriction of `lift` to the source and base set of `T`, as a bundled continuous map.
-- total

--| def Bundle.Trivialization.clift.{u_1, u_2, u_4, u_5} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] {ι : Type u_5} [TopologicalSpace ι]
--|    (T : Bundle.Trivialization F proj) [LocallyCompactPair ι ↑T.baseSet] :
--|    C(↑T.source × C(ι, ↑T.baseSet), C(ι, ↑T.source))
--|   Extension of `liftCM` to continuous maps taking values in `T.baseSet` (local version of
--|   homotopy lifting)
-- total

/-! ## Tags of operations not declared in this module -/
