module

public import Mathlib.LinearAlgebra.LinearPMap
import all Mathlib.LinearAlgebra.LinearPMap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.LinearPMap`

Mirror of `Mathlib.LinearAlgebra.LinearPMap` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.LinearPMap`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def LinearPMap.toFun'.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (f : E →ₛₗ.[σ] F) : ↥f.domain → F
--|   The (semi)linear map as just a function.
-- The coercion to a function on the domain (`adjoint` junk is not its own).
-- total

--| instance LinearPMap.instCoeFunForallSubtypeMemSubmoduleDomain.{u_1, u_2, u_4, u_5}
--|    {R : Type u_1} {S : Type u_2} [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module S F] :
--|    CoeFun (E →ₛₗ.[σ] F) fun f ↦ ↥f.domain → F

--| def LinearPMap.ker.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (f : E →ₛₗ.[σ] F) : Submodule R E
--|   The kernel of a partially defined linear map `E →ₗ.[𝕜] F` as a submodule of `E`.
-- total

--| def LinearPMap.mkSpanSingleton'.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2}
--|    [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E]
--|    {F : Type u_5} [AddCommGroup F] [Module S F] (x : E) (y : F)
--|    (H : ∀ (c : R), c • x = 0 → σ c • y = 0) : E →ₛₗ.[σ] F
--|   The unique `LinearPMap` on `R ∙ x` that sends `x` to `y`. This version works for modules over
--|   rings, and requires a proof of `∀ c, c • x = 0 → c • y = 0`.
-- The proof argument guards it.
-- total

--| abbrev LinearPMap.mkSpanSingleton.{u_7, u_8, u_9, u_10} {K : Type u_7} {L : Type u_8}
--|    {E : Type u_9} {F : Type u_10} [DivisionRing K] [DivisionRing L] {σ : K →+* L}
--|    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module L F] (x : E) (y : F)
--|    (hx : x ≠ 0) : E →ₛₗ.[σ] F
--|   The unique `LinearPMap` on `span R {x}` that sends a non-zero vector `x` to `y`. This version
--|   works for modules over division rings.
-- The proof argument `x ≠ 0` guards it.
-- total

--| def LinearPMap.fst.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4} [AddCommGroup E]
--|    [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F] (p : Submodule R E)
--|    (p' : Submodule R F) : E × F →ₗ.[R] E
--|   Projection to the first coordinate as a `LinearPMap`
-- total

--| def LinearPMap.snd.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4} [AddCommGroup E]
--|    [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F] (p : Submodule R E)
--|    (p' : Submodule R F) : E × F →ₗ.[R] F
--|   Projection to the second coordinate as a `LinearPMap`
-- total

--| instance LinearPMap.le.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : LE (E →ₛₗ.[σ] F)

--| def LinearPMap.eqLocus.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (f g : E →ₛₗ.[σ] F) : Submodule R E
--|   Given two partial linear maps `f`, `g`, the set of points `x` such that both `f` and `g` are
--|   defined at `x` and `f x = g x` form a submodule.
-- total

--| instance LinearPMap.bot.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : Bot (E →ₛₗ.[σ] F)

--| instance LinearPMap.semilatticeInf.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : SemilatticeInf (E →ₛₗ.[σ] F)

--| instance LinearPMap.orderBot.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : OrderBot (E →ₛₗ.[σ] F)

--| def LinearPMap.sup.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (f g : E →ₛₗ.[σ] F)
--|    (h : ∀ (x : ↥f.domain) (y : ↥g.domain), ↑x = ↑y → ↑f x = ↑g y) : E →ₛₗ.[σ] F
--|   Given two partial linear maps that agree on the intersection of their domains, `f.sup g h` is
--|   the unique partial linear map on `f.domain ⊔ g.domain` that agrees with `f` and `g`.
-- The proof argument (agreement on the intersection) guards it.
-- total

--| instance LinearPMap.instZero.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : Zero (E →ₛₗ.[σ] F)

--| instance LinearPMap.instSMul.{u_1, u_2, u_4, u_5, u_7} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] {M : Type u_7} [Monoid M] [DistribMulAction M F]
--|    [SMulCommClass S M F] : SMul M (E →ₛₗ.[σ] F)

--| instance LinearPMap.instMulAction.{u_1, u_2, u_4, u_5, u_7} {R : Type u_1} {S : Type u_2}
--|    [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E]
--|    {F : Type u_5} [AddCommGroup F] [Module S F] {M : Type u_7} [Monoid M]
--|    [DistribMulAction M F] [SMulCommClass S M F] : MulAction M (E →ₛₗ.[σ] F)

--| instance LinearPMap.instNeg.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : Neg (E →ₛₗ.[σ] F)

--| instance LinearPMap.instInvolutiveNeg.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2}
--|    [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E]
--|    {F : Type u_5} [AddCommGroup F] [Module S F] : InvolutiveNeg (E →ₛₗ.[σ] F)

--| instance LinearPMap.instAdd.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : Add (E →ₛₗ.[σ] F)

--| instance LinearPMap.instAddSemigroup.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2}
--|    [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E]
--|    {F : Type u_5} [AddCommGroup F] [Module S F] : AddSemigroup (E →ₛₗ.[σ] F)

--| instance LinearPMap.instAddZeroClass.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2}
--|    [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E]
--|    {F : Type u_5} [AddCommGroup F] [Module S F] : AddZeroClass (E →ₛₗ.[σ] F)

--| instance LinearPMap.instAddMonoid.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : AddMonoid (E →ₛₗ.[σ] F)

--| instance LinearPMap.instAddCommMonoid.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2}
--|    [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E]
--|    {F : Type u_5} [AddCommGroup F] [Module S F] : AddCommMonoid (E →ₛₗ.[σ] F)

--| instance LinearPMap.instVAdd.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : VAdd (E →ₛₗ[σ] F) (E →ₛₗ.[σ] F)

--| instance LinearPMap.instAddAction.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : AddAction (E →ₛₗ[σ] F) (E →ₛₗ.[σ] F)

--| instance LinearPMap.instSub.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] : Sub (E →ₛₗ.[σ] F)

--| instance LinearPMap.instSubtractionCommMonoid.{u_1, u_2, u_4, u_5} {R : Type u_1}
--|    {S : Type u_2} [Ring R] [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E]
--|    [Module R E] {F : Type u_5} [AddCommGroup F] [Module S F] :
--|    SubtractionCommMonoid (E →ₛₗ.[σ] F)

--| def LinearPMap.supSpanSingleton.{u_4, u_5, u_7, u_8} {E : Type u_4} [AddCommGroup E]
--|    {F : Type u_5} [AddCommGroup F] {K : Type u_7} {L : Type u_8} [DivisionRing K]
--|    [DivisionRing L] {σ : K →+* L} [Module K E] [Module L F] (f : E →ₛₗ.[σ] F) (x : E)
--|    (y : F) (hx : x ∉ f.domain) : E →ₛₗ.[σ] F
--|   Extend a `LinearPMap` to `f.domain ⊔ K ∙ x`.
-- The proof argument `x ∉ f.domain` guards it.
-- total

--| def LinearPMap.sSup.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (c : Set (E →ₛₗ.[σ] F))
--|    (hc : DirectedOn (fun x1 x2 ↦ x1 ≤ x2) c) : E →ₛₗ.[σ] F
--|   For a family of (semi)linear maps with a directed domains such that the one defined on a
--|   larger domain restricts to the one defined on the smaller domain, this defines the
--|   (semi)linear map defined on the union of the domains extending all the (semi)linear maps in
--|   the family.
-- The proof argument (directed for `≤`, i.e. compatible) guards it.
-- total

--| def LinearMap.toPMap.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (f : E →ₛₗ[σ] F) (p : Submodule R E) : E →ₛₗ.[σ] F
--|   Restrict a linear map to a submodule, reinterpreting the result as a `LinearPMap`.
-- total

--| def LinearMap.compPMap.{u_1, u_2, u_3, u_4, u_5, u_6} {R : Type u_1} {S : Type u_2}
--|    {T : Type u_3} [Ring R] [Ring S] [Ring T] {σ : R →+* S} {τ : S →+* T} {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module S F]
--|    {G : Type u_6} [AddCommGroup G] [Module T G] {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
--|    (g : F →ₛₗ[τ] G) (f : E →ₛₗ.[σ] F) : E →ₛₗ.[ρ] G
--|   Compose a linear map with a `LinearPMap`
-- total

--| def LinearPMap.codRestrict.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (f : E →ₛₗ.[σ] F) (p : Submodule S F)
--|    (H : ∀ (x : ↥f.domain), ↑f x ∈ p) : E →ₛₗ.[σ] ↥p
--|   Restrict codomain of a `LinearPMap`
-- The proof argument `∀ x, f x ∈ p` guards it.
-- total

--| def LinearPMap.comp.{u_1, u_2, u_3, u_4, u_5, u_6} {R : Type u_1} {S : Type u_2}
--|    {T : Type u_3} [Ring R] [Ring S] [Ring T] {σ : R →+* S} {τ : S →+* T} {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module S F]
--|    {G : Type u_6} [AddCommGroup G] [Module T G] {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
--|    (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) (H : ∀ (x : ↥f.domain), ↑f x ∈ g.domain) :
--|    E →ₛₗ.[ρ] G
--|   Compose two `LinearPMap`s
-- The proof argument `∀ x, f x ∈ g.domain` guards it.
-- total

--| def LinearPMap.coprod.{u_1, u_2, u_4, u_5, u_6} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] {G : Type u_6} [AddCommGroup G] [Module R F] [Module S G]
--|    (f : E →ₛₗ.[σ] G) (g : F →ₛₗ.[σ] G) : E × F →ₛₗ.[σ] G
--|   `f.coprod g` is the partially defined linear map defined on `f.domain × g.domain`, and sending
--|   `p` to `f p.1 + g p.2`.
-- total

--| def LinearPMap.domRestrict.{u_1, u_2, u_4, u_5} {R : Type u_1} {S : Type u_2} [Ring R]
--|    [Ring S] {σ : R →+* S} {E : Type u_4} [AddCommGroup E] [Module R E] {F : Type u_5}
--|    [AddCommGroup F] [Module S F] (f : E →ₛₗ.[σ] F) : Submodule R E → E →ₛₗ.[σ] F
--|   Restrict a partially defined linear map to a submodule of `E` contained in `f.domain`.
-- total

--| def LinearPMap.graph.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F]
--|    (f : E →ₗ.[R] F) : Submodule R (E × F)
--|   The graph of a `LinearPMap` viewed as a submodule on `E × F`.
-- total

--| def Submodule.valFromGraph.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F]
--|    {g : Submodule R (E × F)} (hg : ∀ x ∈ g, x.1 = 0 → x.2 = 0) {a : E}
--|    (ha : a ∈ Submodule.map (LinearMap.fst R E F) g) : F
--|   Auxiliary definition to unfold the existential quantifier.
-- skip: auxiliary definition of `Submodule.toLinearPMapAux` (as documented)

--| def Submodule.toLinearPMapAux.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F]
--|    (g : Submodule R (E × F)) (hg : ∀ x ∈ g, x.1 = 0 → x.2 = 0) :
--|    ↥(Submodule.map (LinearMap.fst R E F) g) →ₗ[R] F
--|   Define a `LinearMap` from its graph.
--|
--|   Helper definition for `LinearPMap`.
-- skip: helper definition of `Submodule.toLinearPMap` (as documented)

--| def Submodule.toLinearPMap.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F]
--|    (g : Submodule R (E × F)) : E →ₗ.[R] F
--|   Define a `LinearPMap` from its graph.
--|
--|   In the case that the submodule is not a graph of a `LinearPMap` then the underlying linear map
--|   is just the zero map.
-- Questionable: the docstring documents the zero map when `g` is not the graph of a
-- `LinearPMap`; that zero map does not have `g` as its graph.
declare_well_defined {R : Type*} [Ring R] {E : Type*} [AddCommGroup E] [Module R E] {F : Type*}
    [AddCommGroup F] [Module R F] (g : Submodule R (E × F)) :
  Submodule.toLinearPMap g if ∀ x : E × F, x ∈ g → x.fst = 0 → x.snd = 0

--| def LinearPMap.inverse.{u_1, u_4, u_5} {R : Type u_1} [Ring R] {E : Type u_4}
--|    [AddCommGroup E] [Module R E] {F : Type u_5} [AddCommGroup F] [Module R F]
--|    (f : E →ₗ.[R] F) : F →ₗ.[R] E
--|   The inverse of a `LinearPMap`.
-- Undocumented junk: the inverse is `toLinearPMap` of the swapped graph, which is a graph
-- only if `f` is injective; otherwise the map on `f.toFun.range` is `0`.
declare_well_defined {R : Type*} [Ring R] {E : Type*} [AddCommGroup E] [Module R E]
    {F : Type*}
    [AddCommGroup F] [Module R F] (f : E →ₗ.[R] F) :
  LinearPMap.inverse f if f.ker = ⊥ by
  · rintro _ ⟨p, hp, rfl⟩ h0
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff f).1 hp
    have h1 : f y = 0 := by rw [hy2]; simpa using h0
    have hmem : (y : E) ∈ f.ker := by simpa [LinearPMap.ker] using h1
    rw [h_wd] at hmem
    simpa [← hy1] using hmem

/-! ## Tags of operations not declared in this module -/
