module

public import Mathlib.MeasureTheory.Function.AEEqFun
import all Mathlib.MeasureTheory.Function.AEEqFun
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.AEEqFun`

Mirror of `Mathlib.MeasureTheory.Function.AEEqFun` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Function.AEEqFun`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.aeEqSetoid.{u_1, u_2} {α : Type u_1} (β : Type u_2)
--|    [MeasurableSpace α] [TopologicalSpace β] (μ : MeasureTheory.Measure α) :
--|    Setoid { f // MeasureTheory.AEStronglyMeasurable f μ }
--|   The equivalence relation of being almost everywhere equal for almost everywhere strongly
--|   measurable functions.
-- total

--| def MeasureTheory.AEEqFun.{u_1, u_2} (α : Type u_1) (β : Type u_2) [MeasurableSpace α]
--|    [TopologicalSpace β] (μ : MeasureTheory.Measure α) : Type (max u_1 u_2)
--|   The space of equivalence classes of almost everywhere strongly measurable functions, where two
--|   strongly measurable functions are equivalent if they agree almost everywhere, i.e., they
--|   differ on a set of measure `0`.
-- total

--| def MeasureTheory.AEEqFun.mk.{u_1, u_5} {α : Type u_1} [MeasurableSpace α]
--|    {μ : MeasureTheory.Measure α} {β : Type u_5} [TopologicalSpace β] (f : α → β)
--|    (hf : MeasureTheory.AEStronglyMeasurable f μ) : α →ₘ[μ] β
--|   Construct the equivalence class `[f]` of an almost everywhere measurable function `f`, based
--|   on the equivalence relation of being almost everywhere equal.
-- total

--| def MeasureTheory.AEEqFun.cast.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β]
--|    (f : α →ₘ[μ] β) : α → β
--|   Coercion from a space of equivalence classes of almost everywhere strongly measurable
--|   functions to functions. We ensure that if `f` has a constant representative, then we choose
--|   that one.
-- Picks a representative of the class (a constant one if there is one): any representative
-- is an honest value (as `ZMod.cast`).
-- total

--| instance MeasureTheory.AEEqFun.instCoeFun.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β] :
--|    CoeFun (α →ₘ[μ] β) fun x ↦ α → β

--| def MeasureTheory.AEEqFun.compQuasiMeasurePreserving.{u_1, u_2, u_3} {α : Type u_1}
--|    {β : Type u_2} {γ : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace γ] [MeasurableSpace β] {ν : MeasureTheory.Measure β}
--|    (g : β →ₘ[ν] γ) (f : α → β)
--|    (hf : MeasureTheory.Measure.QuasiMeasurePreserving f μ ν) : α →ₘ[μ] γ
--|   Composition of an almost everywhere equal function and a quasi-measure-preserving function.
--|
--|   See also `AEEqFun.compMeasurePreserving`.
-- total

--| def MeasureTheory.AEEqFun.compMeasurePreserving.{u_1, u_2, u_3} {α : Type u_1}
--|    {β : Type u_2} {γ : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace γ] [MeasurableSpace β] {ν : MeasureTheory.Measure β}
--|    (g : β →ₘ[ν] γ) (f : α → β) (hf : MeasureTheory.MeasurePreserving f μ ν) : α →ₘ[μ] γ
--|   Composition of an almost everywhere equal function and a quasi-measure-preserving function.
--|
--|   This is an important special case of `AEEqFun.compQuasiMeasurePreserving`. We use a separate
--|   definition so that lemmas that need `f` to be measure preserving can be `@[simp]` lemmas.
-- total

--| def MeasureTheory.AEEqFun.comp.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace β] [TopologicalSpace γ] (g : β → γ) (hg : Continuous g)
--|    (f : α →ₘ[μ] β) : α →ₘ[μ] γ
--|   Given a continuous function `g : β → γ`, and an almost everywhere equal function `[f] : α →ₘ
--|   β`, return the equivalence class of `g ∘ f`, i.e., the almost everywhere equal function `[g ∘
--|   f] : α →ₘ γ`.
-- total

--| def MeasureTheory.AEEqFun.compMeasurable.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace β] [TopologicalSpace γ] [MeasurableSpace β]
--|    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] [MeasurableSpace γ]
--|    [TopologicalSpace.PseudoMetrizableSpace γ] [OpensMeasurableSpace γ]
--|    [SecondCountableTopology γ] (g : β → γ) (hg : Measurable g) (f : α →ₘ[μ] β) :
--|    α →ₘ[μ] γ
--|   Given a measurable function `g : β → γ`, and an almost everywhere equal function `[f] : α →ₘ
--|   β`, return the equivalence class of `g ∘ f`, i.e., the almost everywhere equal function `[g ∘
--|   f] : α →ₘ γ`. This requires that `γ` has a second countable topology.
-- total

--| def MeasureTheory.AEEqFun.pair.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace β] [TopologicalSpace γ] (f : α →ₘ[μ] β) (g : α →ₘ[μ] γ) :
--|    α →ₘ[μ] β × γ
--|   The class of `x ↦ (f x, g x)`.
-- total

--| def MeasureTheory.AEEqFun.comp₂.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {δ : Type u_4} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace δ] [TopologicalSpace β] [TopologicalSpace γ] (g : β → γ → δ)
--|    (hg : Continuous (Function.uncurry g)) (f₁ : α →ₘ[μ] β) (f₂ : α →ₘ[μ] γ) : α →ₘ[μ] δ
--|   Given a continuous function `g : β → γ → δ`, and almost everywhere equal functions `[f₁] : α
--|   →ₘ β` and `[f₂] : α →ₘ γ`, return the equivalence class of the function `fun a => g (f₁ a) (f₂
--|   a)`, i.e., the almost everywhere equal function `[fun a => g (f₁ a) (f₂ a)] : α →ₘ γ`
-- total

--| def MeasureTheory.AEEqFun.comp₂Measurable.{u_1, u_2, u_3, u_4} {α : Type u_1}
--|    {β : Type u_2} {γ : Type u_3} {δ : Type u_4} [MeasurableSpace α]
--|    {μ : MeasureTheory.Measure α} [TopologicalSpace δ] [TopologicalSpace β]
--|    [TopologicalSpace γ] [MeasurableSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
--|    [BorelSpace β] [MeasurableSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ]
--|    [BorelSpace γ] [SecondCountableTopologyEither β γ] [MeasurableSpace δ]
--|    [TopologicalSpace.PseudoMetrizableSpace δ] [OpensMeasurableSpace δ]
--|    [SecondCountableTopology δ] (g : β → γ → δ) (hg : Measurable (Function.uncurry g))
--|    (f₁ : α →ₘ[μ] β) (f₂ : α →ₘ[μ] γ) : α →ₘ[μ] δ
--|   Given a measurable function `g : β → γ → δ`, and almost everywhere equal functions `[f₁] : α
--|   →ₘ β` and `[f₂] : α →ₘ γ`, return the equivalence class of the function `fun a => g (f₁ a) (f₂
--|   a)`, i.e., the almost everywhere equal function `[fun a => g (f₁ a) (f₂ a)] : α →ₘ γ`. This
--|   requires `δ` to have second-countable topology.
-- total

--| def MeasureTheory.AEEqFun.toGerm.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β]
--|    (f : α →ₘ[μ] β) : (MeasureTheory.ae μ).Germ β
--|   Interpret `f : α →ₘ[μ] β` as a germ at `ae μ` forgetting that `f` is almost everywhere
--|   strongly measurable.
-- total

--| def MeasureTheory.AEEqFun.LiftPred.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β]
--|    (p : β → Prop) (f : α →ₘ[μ] β) : Prop
--|   Given a predicate `p` and an equivalence class `[f]`, return true if `p` holds of `f a` for
--|   almost all `a`
-- total

--| def MeasureTheory.AEEqFun.LiftRel.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace β] [TopologicalSpace γ] (r : β → γ → Prop) (f : α →ₘ[μ] β)
--|    (g : α →ₘ[μ] γ) : Prop
--|   Given a relation `r` and equivalence class `[f]` and `[g]`, return true if `r` holds of `(f a,
--|   g a)` for almost all `a`
-- total

--| instance MeasureTheory.AEEqFun.instPreorder.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β]
--|    [Preorder β] : Preorder (α →ₘ[μ] β)

--| instance MeasureTheory.AEEqFun.instPartialOrder.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β]
--|    [PartialOrder β] : PartialOrder (α →ₘ[μ] β)

--| instance MeasureTheory.AEEqFun.instSup.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β]
--|    [SemilatticeSup β] [ContinuousSup β] : Max (α →ₘ[μ] β)

--| instance MeasureTheory.AEEqFun.instInf.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β]
--|    [SemilatticeInf β] [ContinuousInf β] : Min (α →ₘ[μ] β)

--| instance MeasureTheory.AEEqFun.instLattice.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β] [Lattice β]
--|    [TopologicalLattice β] : Lattice (α →ₘ[μ] β)

--| def MeasureTheory.AEEqFun.const.{u_1, u_2} (α : Type u_1) {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β] (b : β) :
--|    α →ₘ[μ] β
--|   The equivalence class of a constant function: `[fun _ : α => b]`, based on the equivalence
--|   relation of being almost everywhere equal
-- total

--| instance MeasureTheory.AEEqFun.instZero.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β] [Zero β] :
--|    Zero (α →ₘ[μ] β)

--| instance MeasureTheory.AEEqFun.instOne.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace β] [One β] :
--|    One (α →ₘ[μ] β)

--| instance MeasureTheory.AEEqFun.instSMul.{u_1, u_3, u_5} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ]
--|    {𝕜 : Type u_5} [SMul 𝕜 γ] [ContinuousConstSMul 𝕜 γ] : SMul 𝕜 (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instAdd.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Add γ]
--|    [ContinuousAdd γ] : Add (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instMul.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Mul γ]
--|    [ContinuousMul γ] : Mul (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instAddMonoid.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [AddMonoid γ]
--|    [ContinuousAdd γ] : AddMonoid (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instAddCommMonoid.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ]
--|    [AddCommMonoid γ] [ContinuousAdd γ] : AddCommMonoid (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instPowNat.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Monoid γ]
--|    [ContinuousMul γ] : Pow (α →ₘ[μ] γ) ℕ

--| instance MeasureTheory.AEEqFun.instMonoid.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Monoid γ]
--|    [ContinuousMul γ] : Monoid (α →ₘ[μ] γ)

--| def MeasureTheory.AEEqFun.toGermMonoidHom.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Monoid γ]
--|    [ContinuousMul γ] : (α →ₘ[μ] γ) →* (MeasureTheory.ae μ).Germ γ
--|   `AEEqFun.toGerm` as a `MonoidHom`.
-- total

--| def MeasureTheory.AEEqFun.toGermAddMonoidHom.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [AddMonoid γ]
--|    [ContinuousAdd γ] : (α →ₘ[μ] γ) →+ (MeasureTheory.ae μ).Germ γ
--|   `AEEqFun.toGerm` as an `AddMonoidHom`.
-- total

--| instance MeasureTheory.AEEqFun.instCommMonoid.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ]
--|    [CommMonoid γ] [ContinuousMul γ] : CommMonoid (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instInv.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Group γ]
--|    [IsTopologicalGroup γ] : Inv (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instNeg.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [AddGroup γ]
--|    [IsTopologicalAddGroup γ] : Neg (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instDiv.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Group γ]
--|    [IsTopologicalGroup γ] : Div (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instSub.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [AddGroup γ]
--|    [IsTopologicalAddGroup γ] : Sub (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instPowInt.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Group γ]
--|    [IsTopologicalGroup γ] : Pow (α →ₘ[μ] γ) ℤ

--| instance MeasureTheory.AEEqFun.instAddGroup.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [AddGroup γ]
--|    [IsTopologicalAddGroup γ] : AddGroup (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instAddCommGroup.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ]
--|    [AddCommGroup γ] [IsTopologicalAddGroup γ] : AddCommGroup (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instGroup.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [Group γ]
--|    [IsTopologicalGroup γ] : Group (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instCommGroup.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ] [CommGroup γ]
--|    [IsTopologicalGroup γ] : CommGroup (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instMulAction.{u_1, u_3, u_5} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ]
--|    {𝕜 : Type u_5} [Monoid 𝕜] [MulAction 𝕜 γ] [ContinuousConstSMul 𝕜 γ] :
--|    MulAction 𝕜 (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instDistribMulAction.{u_1, u_3, u_5} {α : Type u_1}
--|    {γ : Type u_3} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
--|    [TopologicalSpace γ] {𝕜 : Type u_5} [Monoid 𝕜] [AddMonoid γ] [ContinuousAdd γ]
--|    [DistribMulAction 𝕜 γ] [ContinuousConstSMul 𝕜 γ] : DistribMulAction 𝕜 (α →ₘ[μ] γ)

--| instance MeasureTheory.AEEqFun.instModule.{u_1, u_3, u_5} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ]
--|    {𝕜 : Type u_5} [Semiring 𝕜] [AddCommMonoid γ] [ContinuousAdd γ] [Module 𝕜 γ]
--|    [ContinuousConstSMul 𝕜 γ] : Module 𝕜 (α →ₘ[μ] γ)

--| def MeasureTheory.AEEqFun.lintegral.{u_1} {α : Type u_1} [MeasurableSpace α]
--|    {μ : MeasureTheory.Measure α} (f : α →ₘ[μ] ENNReal) : ENNReal
--|   For `f : α → ℝ≥0∞`, define `∫ [f]` to be `∫ f`
-- `lintegral` of a representative (`ℝ≥0∞`-valued, honest).
-- total

--| instance MeasureTheory.AEEqFun.instStarOfContinuousStar.{u_1, u_5} {α : Type u_1}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} {R : Type u_5}
--|    [TopologicalSpace R] [Star R] [ContinuousStar R] : Star (α →ₘ[μ] R)

--| instance MeasureTheory.AEEqFun.instInvolutiveStarOfContinuousStar.{u_1, u_5} {α : Type u_1}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} {R : Type u_5}
--|    [TopologicalSpace R] [InvolutiveStar R] [ContinuousStar R] :
--|    InvolutiveStar (α →ₘ[μ] R)

--| def MeasureTheory.AEEqFun.posPart.{u_1, u_3} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [TopologicalSpace γ]
--|    [LinearOrder γ] [OrderClosedTopology γ] [Zero γ] (f : α →ₘ[μ] γ) : α →ₘ[μ] γ
--|   Positive part of an `AEEqFun`.
-- total

--| def ContinuousMap.toAEEqFun.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
--|    (μ : MeasureTheory.Measure α) [TopologicalSpace α] [BorelSpace α]
--|    [TopologicalSpace β] [SecondCountableTopologyEither α β]
--|    [TopologicalSpace.PseudoMetrizableSpace β] (f : C(α, β)) : α →ₘ[μ] β
--|   The equivalence class of `μ`-almost-everywhere measurable functions associated to a continuous
--|   map.
-- total

--| def ContinuousMap.toAEEqFunMulHom.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] (μ : MeasureTheory.Measure α) [TopologicalSpace α]
--|    [BorelSpace α] [TopologicalSpace β] [SecondCountableTopologyEither α β]
--|    [TopologicalSpace.PseudoMetrizableSpace β] [Group β] [IsTopologicalGroup β] :
--|    C(α, β) →* α →ₘ[μ] β
--|   The `MulHom` from the group of continuous maps from `α` to `β` to the group of equivalence
--|   classes of `μ`-almost-everywhere measurable functions.
-- total

--| def ContinuousMap.toAEEqFunAddHom.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [MeasurableSpace α] (μ : MeasureTheory.Measure α) [TopologicalSpace α]
--|    [BorelSpace α] [TopologicalSpace β] [SecondCountableTopologyEither α β]
--|    [TopologicalSpace.PseudoMetrizableSpace β] [AddGroup β] [IsTopologicalAddGroup β] :
--|    C(α, β) →+ α →ₘ[μ] β
--|   The `AddHom` from the group of continuous maps from `α` to `β` to the group of equivalence
--|   classes of `μ`-almost-everywhere measurable functions.
-- total

--| def ContinuousMap.toAEEqFunLinearMap.{u_1, u_3, u_5} {α : Type u_1} {γ : Type u_3}
--|    [MeasurableSpace α] (μ : MeasureTheory.Measure α) [TopologicalSpace α]
--|    [BorelSpace α] {𝕜 : Type u_5} [Semiring 𝕜] [TopologicalSpace γ]
--|    [TopologicalSpace.PseudoMetrizableSpace γ] [AddCommGroup γ] [Module 𝕜 γ]
--|    [IsTopologicalAddGroup γ] [ContinuousConstSMul 𝕜 γ]
--|    [SecondCountableTopologyEither α γ] : C(α, γ) →ₗ[𝕜] α →ₘ[μ] γ
--|   The linear map from the group of continuous maps from `α` to `β` to the group of equivalence
--|   classes of `μ`-almost-everywhere measurable functions.
-- total

/-! ## Tags of operations not declared in this module -/
