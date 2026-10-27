import FormalConjecturesForMathlib.NumberTheory.Lacunary
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlibNew.Mathlib.Data.EReal.Operations
import WellDefinedMathlibNew.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlibNew.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlibNew.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedMathlibNew.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.Lacunary`

Mirror of `FormalConjecturesForMathlib.NumberTheory.Lacunary` (see `new/scripts/mirror.py`). The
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
