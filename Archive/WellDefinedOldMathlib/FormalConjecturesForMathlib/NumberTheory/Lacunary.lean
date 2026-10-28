import FormalConjecturesForMathlib.NumberTheory.Lacunary
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.EReal.Operations
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedOldMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedOldMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.Lacunary`

Mirror of `FormalConjecturesForMathlib.NumberTheory.Lacunary` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.Lacunary`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsLacunary (n : ℕ → ℕ) : Prop
--|   Say a sequence is lacunary if there exists some $\lambda > 1$ such that $a_{n+1}/a_n >
--|   \lambda$ for all sufficiently large $n$.
-- total

--| def IsLacunaryReal (a : ℕ → ℝ) : Prop
--|   The real-valued analogue of `IsLacunary`.
-- total

--| def IsSublacunary (m : ℕ → ℕ) : Prop
-- A `Tendsto` Prop; ratios `m (n + 1) / 0` at infinitely many `n` (junk `0`) correctly
-- make it false.
-- total

/-! ## Tags of operations not declared in this module -/
