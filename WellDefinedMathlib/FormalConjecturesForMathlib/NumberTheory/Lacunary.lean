module

public import FormalConjecturesForMathlib.NumberTheory.Lacunary
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.Lacunary`

Mirror of `FormalConjecturesForMathlib.NumberTheory.Lacunary` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.Lacunary`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
