import FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlib.Mathlib.Basic.Real.ENatENNReal
import WellDefinedMathlib.Mathlib.Data.EReal.Inv
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Continuum
import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne`

Mirror of `FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne` (see
`old/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop
--|   A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed on an interval
--|   `[a, b]` if for every subinterval `[c, d]` of `[a, b]` we have `lim_{n→ ∞} |{s_1, ..., s_n} ∩
--|   [c, d]| / n = (d - c)/(b-a)`
-- total

--| def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop
--|   A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed modulo 1 or
--|   uniformly distributed modulo 1 if the sequence of the fractional parts of `a_n`, denoted by
--|   `(a_n)` or by `a_n − ⌊a_n⌋`, is equidistributed in the interval `[0, 1]`.
-- total

/-! ## Tags of operations not declared in this module -/
