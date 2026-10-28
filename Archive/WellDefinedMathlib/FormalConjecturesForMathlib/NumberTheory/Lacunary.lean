import FormalConjecturesForMathlib.NumberTheory.Lacunary
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Data.EReal.Operations
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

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
