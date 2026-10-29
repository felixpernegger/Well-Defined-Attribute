module

public import FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne
import all FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Continuum
public import WellDefinedMathlib.Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne`

Mirror of `FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.Equidistribution.ModOne`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
