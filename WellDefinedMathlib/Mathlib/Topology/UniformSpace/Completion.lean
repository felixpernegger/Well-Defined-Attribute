module

public import Mathlib.Topology.UniformSpace.Completion
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.UniformSpace.Completion`

The tags that can first be stated in `Mathlib.Topology.UniformSpace.Completion` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def CauchyFilter.extend.{u, v} {α : Type u} [UniformSpace α] {β : Type v} [UniformSpace β]
--|    (f : α → β) : CauchyFilter α → β
--|   Extend a uniformly continuous function `α → β` to a function `CauchyFilter α → β`. Outputs
--|   junk when `f` is not uniformly continuous.
-- `CompleteSpace β` added: otherwise the extension (a `limUnder`) is junk at Cauchy filters
-- whose image does not converge (questionable). `T0Space β` (needed for
-- `extend_pureCauchy`) is left out as an almost always present separation axiom.
declare_well_defined {α : Type*} [UniformSpace α] {β : Type*} [UniformSpace β] (f : α → β) :
    CauchyFilter.extend f if [UniformContinuous f, CompleteSpace β]

--| def UniformSpace.Completion.extension.{u_1, u_2} {α : Type u_1} [UniformSpace α]
--|    {β : Type u_2} [UniformSpace β] (f : α → β) : UniformSpace.Completion α → β
--|   "Extension" to the completion. It is defined for any map `f` but returns an arbitrary constant
--|   value if `f` is not uniformly continuous
-- Questionable: the arbitrary constant for non-uniformly continuous
-- `f` is documented. `CompleteSpace β` is added as for `CauchyFilter.extend`; `T0Space β` is
-- left out.
declare_well_defined {α : Type*} [UniformSpace α] {β : Type*} [UniformSpace β] (f : α → β) :
  UniformSpace.Completion.extension f if [UniformContinuous f, CompleteSpace β]

--| def UniformSpace.Completion.map.{u_1, u_2} {α : Type u_1} [UniformSpace α] {β : Type u_2}
--|    [UniformSpace β] (f : α → β) : UniformSpace.Completion α → UniformSpace.Completion β
--|   Completion functor acting on morphisms
-- A constant map if `f` is not uniformly continuous (via `extension`).
declare_well_defined {α : Type*} [UniformSpace α] {β : Type*} [UniformSpace β] (f : α → β) :
  UniformSpace.Completion.map f if UniformContinuous f

--| def UniformSpace.Completion.extension₂.{u_1, u_2, u_3} {α : Type u_1} [UniformSpace α]
--|    {β : Type u_2} [UniformSpace β] {γ : Type u_3} [UniformSpace γ] (f : α → β → γ) :
--|    UniformSpace.Completion α → UniformSpace.Completion β → γ
--|   Extend a two variable map to the Hausdorff completions.
-- As `extension` (`extension₂_coe_coe` needs `UniformContinuous₂ f`).
declare_well_defined {α : Type*} [UniformSpace α] {β : Type*} [UniformSpace β] {γ : Type*}
    [UniformSpace γ] (f : α → β → γ) :
  UniformSpace.Completion.extension₂ f if [UniformContinuous₂ f, CompleteSpace γ]

--| def UniformSpace.Completion.map₂.{u_1, u_2, u_3} {α : Type u_1} [UniformSpace α]
--|    {β : Type u_2} [UniformSpace β] {γ : Type u_3} [UniformSpace γ] (f : α → β → γ) :
--|    UniformSpace.Completion α → UniformSpace.Completion β → UniformSpace.Completion γ
--|   Lift a two variable map to the Hausdorff completions.
declare_well_defined {α : Type*} [UniformSpace α] {β : Type*} [UniformSpace β] {γ : Type*}
    [UniformSpace γ] (f : α → β → γ) :
  UniformSpace.Completion.map₂ f if UniformContinuous₂ f

/-! ## Tags of operations not declared in this module -/
