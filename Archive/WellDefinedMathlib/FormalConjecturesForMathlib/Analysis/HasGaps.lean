import FormalConjecturesForMathlib.Analysis.HasGaps
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.HasGaps`

Mirror of `FormalConjecturesForMathlib.Analysis.HasGaps` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.HasGaps`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def HasFabryGaps (n : ℕ → ℕ) : Prop
--|   A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fabry gaps if `nₖ / k → ∞`. This
--|   is the terminology adopted in [Wa01] and some other sources.
-- total

--| def HasFejerGaps (n : ℕ → ℕ) : Prop
--|   A sequence of natural numbers `n₀ < n₁ < ...` is said to have Fejér gaps if `∑' 1 / nₖ < ∞`.
--|   This is the terminology adopted in [Wa01] and some other sources.
-- `Summable`, not a `tsum`.
-- total

/-! ## Tags of operations not declared in this module -/
