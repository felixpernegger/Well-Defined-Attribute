module

public import Mathlib.MeasureTheory.Function.SimpleFunc
import all Mathlib.MeasureTheory.Function.SimpleFunc
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.SimpleFunc`

Mirror of `Mathlib.MeasureTheory.Function.SimpleFunc` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Function.SimpleFunc`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance MeasureTheory.SimpleFunc.instFunLike.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] : FunLike (MeasureTheory.SimpleFunc α β) α β

--| def MeasureTheory.SimpleFunc.ofFinite.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] (f : α → β) :
--|    MeasureTheory.SimpleFunc α β
--|   Simple function defined on a finite type.
-- total

--| def MeasureTheory.SimpleFunc.ofIsEmpty.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [IsEmpty α] : MeasureTheory.SimpleFunc α β
--|   Simple function defined on the empty type.
-- total

--| def MeasureTheory.SimpleFunc.range.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] (f : MeasureTheory.SimpleFunc α β) : Finset β
--|   Range of a simple function `α →ₛ β` as a `Finset β`.
-- The (finite) range; empty for an empty domain, which is honest.
-- total

--| def MeasureTheory.SimpleFunc.const.{u_5, u_6} (α : Type u_5) {β : Type u_6}
--|    [MeasurableSpace α] (b : β) : MeasureTheory.SimpleFunc α β
--|   Constant function as a `SimpleFunc`.
-- total

--| def MeasureTheory.SimpleFunc.piecewise.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] (s : Set α) (hs : MeasurableSet s)
--|    (f g : MeasureTheory.SimpleFunc α β) : MeasureTheory.SimpleFunc α β
--|   If-then-else as a `SimpleFunc`.
-- total

--| def MeasureTheory.SimpleFunc.dite.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] (s : Set α) (hs : MeasurableSet s)
--|    (f : MeasureTheory.SimpleFunc (↑s) β) (g : MeasureTheory.SimpleFunc (↑sᶜ) β) :
--|    MeasureTheory.SimpleFunc α β
--|   Dependent If-then-else as a `SimpleFunc`.
-- total

--| def MeasureTheory.SimpleFunc.bind.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] (f : MeasureTheory.SimpleFunc α β)
--|    (g : β → MeasureTheory.SimpleFunc α γ) : MeasureTheory.SimpleFunc α γ
--|   If `f : α →ₛ β` is a simple function and `g : β → α →ₛ γ` is a family of simple functions,
--|   then `f.bind g` binds the first argument of `g` to `f`. In other words, `f.bind g a = g (f a)
--|   a`.
-- total

--| def MeasureTheory.SimpleFunc.map.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] (g : β → γ) (f : MeasureTheory.SimpleFunc α β) :
--|    MeasureTheory.SimpleFunc α γ
--|   Given a function `g : β → γ` and a simple function `f : α →ₛ β`, `f.map g` return the simple
--|   function `g ∘ f : α →ₛ γ`
-- total

--| def MeasureTheory.SimpleFunc.comp.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] [MeasurableSpace β]
--|    (f : MeasureTheory.SimpleFunc β γ) (g : α → β) (hgm : Measurable g) :
--|    MeasureTheory.SimpleFunc α γ
--|   Composition of a `SimpleFun` and a measurable function is a `SimpleFunc`.
-- total

--| def MeasureTheory.SimpleFunc.extend.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] [MeasurableSpace β]
--|    (f₁ : MeasureTheory.SimpleFunc α γ) (g : α → β) (hg : MeasurableEmbedding g)
--|    (f₂ : MeasureTheory.SimpleFunc β γ) : MeasureTheory.SimpleFunc β γ
--|   Extend a `SimpleFunc` along a measurable embedding: `f₁.extend g hg f₂` is the function `F : β
--|   →ₛ γ` such that `F ∘ g = f₁` and `F y = f₂ y` whenever `y ∉ range g`.
-- total

--| def MeasureTheory.SimpleFunc.seq.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] (f : MeasureTheory.SimpleFunc α (β → γ))
--|    (g : MeasureTheory.SimpleFunc α β) : MeasureTheory.SimpleFunc α γ
--|   If `f` is a simple function taking values in `β → γ` and `g` is another simple function with
--|   the same domain and codomain `β`, then `f.seq g = f a (g a)`.
-- total

--| def MeasureTheory.SimpleFunc.pair.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] (f : MeasureTheory.SimpleFunc α β)
--|    (g : MeasureTheory.SimpleFunc α γ) : MeasureTheory.SimpleFunc α (β × γ)
--|   Combine two simple functions `f : α →ₛ β` and `g : α →ₛ β` into `fun a => (f a, g a)`.
-- total

--| instance MeasureTheory.SimpleFunc.instOne.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [One β] : One (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instZero.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Zero β] : Zero (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instMul.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Mul β] : Mul (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instAdd.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Add β] : Add (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instSub.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Sub β] : Sub (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instDiv.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Div β] : Div (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNeg.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Neg β] : Neg (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instInv.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Inv β] : Inv (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instSup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Max β] : Max (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instInf.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Min β] : Min (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instLE.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [LE β] : LE (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instSMul.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {K : Type u_5} [SMul K β] :
--|    SMul K (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instVAdd.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {K : Type u_5} [VAdd K β] :
--|    VAdd K (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.hasNatSMul.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [AddMonoid β] : SMul ℕ (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.hasNatPow.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Monoid β] : Pow (MeasureTheory.SimpleFunc α β) ℕ

--| instance MeasureTheory.SimpleFunc.hasIntPow.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [DivInvMonoid β] : Pow (MeasureTheory.SimpleFunc α β) ℤ

--| instance MeasureTheory.SimpleFunc.instAddMonoid.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [AddMonoid β] : AddMonoid (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instAddCommMonoid.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [AddCommMonoid β] : AddCommMonoid (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instAddGroup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [AddGroup β] : AddGroup (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instAddCommGroup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [AddCommGroup β] : AddCommGroup (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instMonoid.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Monoid β] : Monoid (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instCommMonoid.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [CommMonoid β] : CommMonoid (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instGroup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Group β] : Group (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instCommGroup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [CommGroup β] : CommGroup (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instMulAction.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {K : Type u_5} [Monoid K] [MulAction K β] :
--|    MulAction K (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instModule.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {K : Type u_5} [Semiring K] [AddCommMonoid β] [Module K β] :
--|    Module K (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNonUnitalNonAssocSemiring.{u_1, u_2} {α : Type u_1}
--|    {β : Type u_2} [MeasurableSpace α] [NonUnitalNonAssocSemiring β] :
--|    NonUnitalNonAssocSemiring (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNonUnitalSemiring.{u_1, u_2} {α : Type u_1}
--|    {β : Type u_2} [MeasurableSpace α] [NonUnitalSemiring β] :
--|    NonUnitalSemiring (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNatCast.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [NatCast β] : NatCast (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNonAssocSemiring.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [NonAssocSemiring β] :
--|    NonAssocSemiring (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instIntCast.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [IntCast β] : IntCast (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNonAssocRing.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [NonAssocRing β] : NonAssocRing (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNonUnitalCommSemiring.{u_1, u_2} {α : Type u_1}
--|    {β : Type u_2} [MeasurableSpace α] [NonUnitalCommSemiring β] :
--|    NonUnitalCommSemiring (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instCommSemiring.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [CommSemiring β] : CommSemiring (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNonUnitalCommRing.{u_1, u_2} {α : Type u_1}
--|    {β : Type u_2} [MeasurableSpace α] [NonUnitalCommRing β] :
--|    NonUnitalCommRing (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instCommRing.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [CommRing β] : CommRing (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instSemiring.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Semiring β] : Semiring (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instNonUnitalRing.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [NonUnitalRing β] : NonUnitalRing (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instRing.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Ring β] : Ring (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instAlgebra.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {K : Type u_5} [CommSemiring K] [Semiring β] [Algebra K β] :
--|    Algebra K (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instStar.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Star β] : Star (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instInvolutiveStar.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [InvolutiveStar β] :
--|    InvolutiveStar (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instStarAddMonoid.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [AddMonoid β] [StarAddMonoid β] :
--|    StarAddMonoid (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instStarMul.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Mul β] [StarMul β] : StarMul (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instStarRing.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [NonUnitalNonAssocSemiring β] [StarRing β] :
--|    StarRing (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instPreorder.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Preorder β] : Preorder (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instPartialOrder.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [PartialOrder β] : PartialOrder (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instOrderBot.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [LE β] [OrderBot β] : OrderBot (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instOrderTop.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [LE β] [OrderTop β] : OrderTop (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instSemilatticeInf.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [SemilatticeInf β] :
--|    SemilatticeInf (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instSemilatticeSup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [SemilatticeSup β] :
--|    SemilatticeSup (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instLattice.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Lattice β] : Lattice (MeasureTheory.SimpleFunc α β)

--| instance MeasureTheory.SimpleFunc.instBoundedOrder.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [LE β] [BoundedOrder β] :
--|    BoundedOrder (MeasureTheory.SimpleFunc α β)

--| def MeasureTheory.SimpleFunc.restrict.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [Zero β] (f : MeasureTheory.SimpleFunc α β) (s : Set α) :
--|    MeasureTheory.SimpleFunc α β
--|   Restrict a simple function `f : α →ₛ β` to a set `s`. If `s` is measurable, then `f.restrict s
--|   a = if a ∈ s then f a else 0`, otherwise `f.restrict s = const α 0`.
-- Questionable: the docstring documents `f.restrict s = const α 0` for
-- non-measurable `s` (`restrict_of_not_measurable`), which is not the restriction `s.indicator f`.
declare_well_defined {α β : Type*} [MeasurableSpace α] [Zero β] (f : MeasureTheory.SimpleFunc α β)
    (s : Set α) :
  MeasureTheory.SimpleFunc.restrict f s if MeasurableSet s

--| def MeasureTheory.SimpleFunc.approx.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] [SemilatticeSup β] [OrderBot β] [Zero β] (i : ℕ → β) (f : α → β)
--|    (n : ℕ) : MeasureTheory.SimpleFunc α β
--|   Fix a sequence `i : ℕ → β`. Given a function `α → β`, its `n`-th approximation by simple
--|   functions is defined so that in case `β = ℝ≥0∞` it sends each `a` to the supremum of the set
--|   `{i k | k ≤ n ∧ i k ≤ f a}`, see `approx_apply` and `iSup_approx_apply` for details.
-- A supremum of `restrict (const α (i k)) {a | i k ≤ f a}`: the `restrict` junk `0` when these
-- sets are not measurable (`approx_apply` needs `Measurable f`).
-- trusted: false obligation, the body needs `MeasurableSet {a | i k ≤ f a}` for every `k`, not only
-- `k < n`
declare_well_defined trusted {α β : Type*} [MeasurableSpace α] [SemilatticeSup β] [OrderBot β]
    [Zero β]
    (i : ℕ → β) (f : α → β) (n : ℕ) :
  MeasureTheory.SimpleFunc.approx i f n if ∀ k < n, MeasurableSet {a | i k ≤ f a}

--| def MeasureTheory.SimpleFunc.ennrealRatEmbed (n : ℕ) : ENNReal
--|   A sequence of `ℝ≥0∞`s such that its range is the set of non-negative rational numbers.
-- A sequence whose range is the non-negative rationals, as documented (every value lies in it).
-- total

--| def MeasureTheory.SimpleFunc.eapprox.{u_1} {α : Type u_1} [MeasurableSpace α] :
--|    (α → ENNReal) → ℕ → MeasureTheory.SimpleFunc α ENNReal
--|   Approximate a function `α → ℝ≥0∞` by a sequence of simple functions.
-- "Approximate a function `α → ℝ≥0∞` by a sequence of simple functions": the `restrict` junk
-- `0` on the non-measurable sets `{a | q ≤ f a}` makes it no approximation (`iSup_eapprox_apply`
-- needs `Measurable f`; the sets for rational `q` generate the Borel sets, so this is exact).
declare_well_defined {α : Type*} [MeasurableSpace α] (f : α → ENNReal) (n : ℕ) :
  MeasureTheory.SimpleFunc.eapprox f n if Measurable f by
  · intro k _
    exact measurableSet_le measurable_const h_wd

--| def MeasureTheory.SimpleFunc.eapproxDiff.{u_1} {α : Type u_1} [MeasurableSpace α]
--|    (f : α → ENNReal) : ℕ → MeasureTheory.SimpleFunc α NNReal
--|   Approximate a function `α → ℝ≥0∞` by a series of simple functions taking their values in
--|   `ℝ≥0`.
-- The increments of `eapprox f`, which only approximates `f` for measurable `f`
-- (`tsum_eapproxDiff` needs `Measurable f`); see `eapprox`.
-- trusted: false obligation, the body needs every `eapprox` value `≠ ⊤` (`toNNReal` junk)
declare_well_defined trusted {α : Type*} [MeasurableSpace α] (f : α → ENNReal) (n : ℕ) :
  MeasureTheory.SimpleFunc.eapproxDiff f n if Measurable f

--| def MeasureTheory.SimpleFunc.lintegral.{u_1} {α : Type u_1} {_m : MeasurableSpace α}
--|    (f : MeasureTheory.SimpleFunc α ENNReal) (μ : MeasureTheory.Measure α) : ENNReal
--|   Integral of a simple function whose codomain is `ℝ≥0∞`.
-- total

--| def MeasureTheory.SimpleFunc.lintegralₗ.{u_1} {α : Type u_1} {m : MeasurableSpace α} :
--|    MeasureTheory.SimpleFunc α ENNReal →ₗ[ENNReal]
--|      MeasureTheory.Measure α →ₗ[ENNReal] ENNReal
--|   Integral of a simple function `α →ₛ ℝ≥0∞` as a bilinear map.
-- total

--| def MeasureTheory.SimpleFunc.FinMeasSupp.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Zero β]
--|    {_m : MeasurableSpace α} (f : MeasureTheory.SimpleFunc α β)
--|    (μ : MeasureTheory.Measure α) : Prop
--|   A `SimpleFunc` has finite measure support if it is equal to `0` outside of a set of finite
--|   measure.
-- total

/-! ## Tags of operations not declared in this module -/
