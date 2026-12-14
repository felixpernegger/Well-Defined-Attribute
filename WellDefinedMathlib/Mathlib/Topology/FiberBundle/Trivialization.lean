module

public import Mathlib.Topology.FiberBundle.Trivialization
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Well-definedness tags for `Mathlib.Topology.FiberBundle.Trivialization`

The tags that can first be stated in `Mathlib.Topology.FiberBundle.Trivialization` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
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

--| def Bundle.Trivialization.lift.{u_1, u_2, u_4} {B : Type u_1} {F : Type u_2}
--|    {Z : Type u_4} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
--|    [TopologicalSpace Z] (T : Bundle.Trivialization F proj) (z : Z) (b : B) : Z
--|   The local lifting through a Trivialization `T` from the base to the leaf containing `z`.
-- `T.invFun (b, (T z).2)`: junk unless `z ∈ T.source` and `b ∈ T.baseSet` (`liftCM`).
declare_well_defined {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] {proj : Z → B}
    [TopologicalSpace Z] (T : Bundle.Trivialization F proj) (z : Z) (b : B) :
  T.lift z b if [proj z ∈ T.baseSet, b ∈ T.baseSet]

/-! ## Tags of operations not declared in this module -/
