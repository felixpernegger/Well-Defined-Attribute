module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import all Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Prod

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue`

The tags that can first be stated in `Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.singularPart.{u_2} {α : Type u_2} {m : MeasurableSpace α}
--|    (μ ν : MeasureTheory.Measure α) : MeasureTheory.Measure α
--|   If a pair of measures `HaveLebesgueDecomposition`, then `singularPart` chooses the measure
--|   from `HaveLebesgueDecomposition`, otherwise it returns the zero measure. For sigma-finite
--|   measures, `μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)`.
-- The zero measure without a Lebesgue decomposition
-- (`singularPart_of_not_haveLebesgueDecomposition`), documented as a fallback.
declare_well_defined {α : Type*} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) :
  MeasureTheory.Measure.singularPart μ ν if
  MeasureTheory.Measure.HaveLebesgueDecomposition μ ν

--| def MeasureTheory.Measure.rnDeriv.{u_2} {α : Type u_2} {m : MeasurableSpace α}
--|    (μ ν : MeasureTheory.Measure α) : α → ENNReal
--|   If a pair of measures `HaveLebesgueDecomposition`, then `rnDeriv` chooses the measurable
--|   function from `HaveLebesgueDecomposition`, otherwise it returns the zero function. For sigma-
--|   finite measures, `μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)`.
-- The zero function without a Lebesgue decomposition
-- (`rnDeriv_of_not_haveLebesgueDecomposition`), documented as a fallback.
declare_well_defined {α : Type*} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) :
  MeasureTheory.Measure.rnDeriv μ ν if MeasureTheory.Measure.HaveLebesgueDecomposition μ ν

/-! ## Tags of operations not declared in this module -/
