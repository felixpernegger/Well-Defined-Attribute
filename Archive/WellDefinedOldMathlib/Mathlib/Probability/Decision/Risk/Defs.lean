import Mathlib.Probability.Decision.Risk.Defs
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.ZMod.Basic
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Measure.Count
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
import WellDefinedOldMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Probability.Decision.Risk.Defs`

Mirror of `Mathlib.Probability.Decision.Risk.Defs` (see `Archive/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Probability.Decision.Risk.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ProbabilityTheory.avgRisk.{u_1, u_2, u_3} {Θ : Type u_1} {𝓧 : Type u_2} {𝓨 : Type u_3}
--|    {mΘ : MeasurableSpace Θ} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
--|    (ℓ : Θ → 𝓨 → ENNReal) (P : ProbabilityTheory.Kernel Θ 𝓧)
--|    (κ : ProbabilityTheory.Kernel 𝓧 𝓨) (π : MeasureTheory.Measure Θ) : ENNReal
--|   The average risk of an estimator `κ` on an estimation task with loss `ℓ` and data generating
--|   kernel `P` with respect to a prior `π`.
-- A lower integral in `ℝ≥0∞`; `0` for empty spaces is the honest value.
-- total

--| def ProbabilityTheory.bayesRisk.{u_1, u_2, u_3} {Θ : Type u_1} {𝓧 : Type u_2}
--|    {𝓨 : Type u_3} {mΘ : MeasurableSpace Θ} {m𝓧 : MeasurableSpace 𝓧} [MeasurableSpace 𝓨]
--|    (ℓ : Θ → 𝓨 → ENNReal) (P : ProbabilityTheory.Kernel Θ 𝓧)
--|    (π : MeasureTheory.Measure Θ) : ENNReal
--|   The Bayes risk with respect to a prior `π`, defined as the infimum of the average risks of all
--|   estimators.
-- An infimum in `ℝ≥0∞`: `∞` without Markov kernels (`bayesRisk_of_isEmpty'`) is the
-- honest `⨅ ∅`; `0` for empty `𝓧` or `Θ` is the honest risk.
-- total

--| def ProbabilityTheory.minimaxRisk.{u_1, u_2, u_3} {Θ : Type u_1} {𝓧 : Type u_2}
--|    {𝓨 : Type u_3} {mΘ : MeasurableSpace Θ} {m𝓧 : MeasurableSpace 𝓧} [MeasurableSpace 𝓨]
--|    (ℓ : Θ → 𝓨 → ENNReal) (P : ProbabilityTheory.Kernel Θ 𝓧) : ENNReal
--|   The minimax risk, defined as the infimum over estimators of the maximal risk of the estimator.
-- An infimum in `ℝ≥0∞`, as `bayesRisk`.
-- total

/-! ## Tags of operations not declared in this module -/
