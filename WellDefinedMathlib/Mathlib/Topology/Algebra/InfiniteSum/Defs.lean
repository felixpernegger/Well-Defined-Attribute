module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import all Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.Algebra.InfiniteSum.Defs`

Mirror of `Mathlib.Topology.Algebra.InfiniteSum.Defs` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Topology.Algebra.InfiniteSum.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HasProd.{u_1, u_2} {α : Type u_1} {β : Type u_2} [CommMonoid α] [TopologicalSpace α]
--|    (f : β → α) (a : α) (L : SummationFilter β := SummationFilter.unconditional β) :
--|    Prop
--|   `HasProd f a L` means that the (potentially infinite) product of the `f b` for `b : β`
--|   converges to `a` along the SummationFilter `L`.
--|
--|   By default `L` is the `unconditional` one, corresponding to the limit of all finite sets
--|   towards the entire type. So we take the product over bigger and bigger finite sets. This
--|   product operation is invariant under permuting the terms (while products for more general
--|   summation filters usually are not).
--|   …
-- total

--| def HasSum.{u_1, u_2} {α : Type u_1} {β : Type u_2} [AddCommMonoid α] [TopologicalSpace α]
--|    (f : β → α) (a : α) (L : SummationFilter β := SummationFilter.unconditional β) :
--|    Prop
--|   `HasSum f a L` means that the (potentially infinite) sum of the `f b` for `b : β` converges to
--|   `a` along the SummationFilter `L`.
--|
--|   By default `L` is the `unconditional` one, corresponding to the limit of all finite sets
--|   towards the entire type. So we take the sum over bigger and bigger finite sets. This sum
--|   operation is invariant under permuting the terms (while sums for more general summation
--|   filters usually are not). This is based on Mario Carneiro's [infinite sum `df-tsms` in
--|   …
-- total

--| def Multipliable.{u_1, u_2} {α : Type u_1} {β : Type u_2} [CommMonoid α]
--|    [TopologicalSpace α] (f : β → α)
--|    (L : SummationFilter β := SummationFilter.unconditional β) : Prop
--|   `Multipliable f` means that `f` has some (infinite) product with respect to `L`. Use `tprod`
--|   to get the value.
-- total

--| def Summable.{u_1, u_2} {α : Type u_1} {β : Type u_2} [AddCommMonoid α]
--|    [TopologicalSpace α] (f : β → α)
--|    (L : SummationFilter β := SummationFilter.unconditional β) : Prop
--|   `Summable f` means that `f` has some (infinite) sum with respect to `L`. Use `tsum` to get the
--|   value.
-- Questionable: `Summable f` (unconditional) only needs `f` cofinitely. Finitely many terms do not
-- change summability in topological groups (`Summable.congr_cofinite`), which covers every use in
-- the benchmarks (`ℝ`, `ℂ`), but not in every topological monoid. `tsum f` keeps needing `f`
-- everywhere: its value depends on every term.
-- trusted: delegation, the eventual `DefinedAt (f x)` condition does not show `DefinedAt (f a)` for
-- every `a`
declare_well_defined trusted {α β : Type*} [AddCommMonoid α] [TopologicalSpace α] (f : β → α) :
  Summable f if [∀ᶠ x in Filter.cofinite, DefinedAt (f x)]

--| def tprod.{u_4, u_5} {α : Type u_4} {β : Type u_5} [CommMonoid α] [TopologicalSpace α]
--|    (f : β → α) (L : SummationFilter β := SummationFilter.unconditional β) : α
--|   `∏' i, f i` is the unconditional product of `f`, if it exists, or 1 otherwise.
--|
--|   More generally, if `L` is a `SummationFilter`, `∏'[L] i, f i` is the product of `f` with
--|   respect to `L` if it exists, and `1` otherwise.
--|
--|   (Note that even if the unconditional product exists, it might not be unique if the topology is
--|   not separated. When the multiplicative support of `f` is finite, we make the most reasonable
--|   …
-- As `tsum`: `1` if the product does not converge.
declare_well_defined {α β : Type*} [CommMonoid α] [TopologicalSpace α] (f : β → α) :
  tprod f if Multipliable f by
  -- The branch of a finite support (Mathlib v4.36.0): `finprod` of an indicator.
  show (Function.mulSupport _).Finite
  rw [Function.mulSupport_comp_eq_preimage, Set.mulSupport_mulIndicator, Set.inter_comm]
  exact (‹_ ∧ Set.Finite _›).2.preimage PLift.down_injective.injOn

--| def tsum.{u_4, u_5} {α : Type u_4} {β : Type u_5} [AddCommMonoid α] [TopologicalSpace α]
--|    (f : β → α) (L : SummationFilter β := SummationFilter.unconditional β) : α
--|   `∑' i, f i` is the unconditional sum of `f` if it exists, or 0 otherwise.
--|
--|   More generally, if `L` is a `SummationFilter`, `∑'[L] i, f i` is the sum of `f` with respect
--|   to `L` if it exists, and `0` otherwise.
--|
--|   (Note that even if the unconditional sum exists, it might not be unique if the topology is not
--|   separated. When the support of `f` is finite, we make the most reasonable choice, to use the
--|   …
declare_well_defined {α β : Type*} [AddCommMonoid α] [TopologicalSpace α] (f : β → α) :
  tsum f if Summable f by
  -- As `tprod`.
  show (Function.support _).Finite
  rw [Function.support_comp_eq_preimage, Set.support_indicator, Set.inter_comm]
  exact (‹_ ∧ Set.Finite _›).2.preimage PLift.down_injective.injOn

/-! ## Tags of operations not declared in this module -/
