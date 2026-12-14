module

public import Mathlib.MeasureTheory.Function.SimpleFunc
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.SimpleFunc`

The tags that can first be stated in `Mathlib.MeasureTheory.Function.SimpleFunc` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
