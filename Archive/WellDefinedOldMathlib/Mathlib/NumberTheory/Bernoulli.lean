import Mathlib.NumberTheory.Bernoulli
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedOldMathlib.Mathlib.Algebra.Module.SpanRank
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedOldMathlib.Mathlib.Data.EReal.Operations
import WellDefinedOldMathlib.Mathlib.FieldTheory.Minpoly.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Determinant
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedOldMathlib.Mathlib.NumberTheory.Padics.PadicNorm
import WellDefinedOldMathlib.Mathlib.RingTheory.PowerSeries.Derivative
import WellDefinedOldMathlib.Mathlib.RingTheory.PowerSeries.Inverse
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Bernoulli`

Mirror of `Mathlib.NumberTheory.Bernoulli` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Bernoulli`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def bernoulli' (n : ℕ) : ℚ
--|   The Bernoulli numbers: the $n$-th Bernoulli number $B_n$ is defined recursively via $$B_n = 1
--|   - \sum_{k < n} \binom{n}{k}\frac{B_k}{n+1-k}$$
-- total

--| def bernoulli'PowerSeries.{u_1} (A : Type u_1) [CommRing A] [Algebra ℚ A] : PowerSeries A
--|   The exponential generating function for the Bernoulli numbers `bernoulli' n`.
-- total

--| def bernoulli (n : ℕ) : ℚ
--|   The Bernoulli numbers are defined to be `bernoulli'` with a parity sign.
-- total

--| def bernoulliPowerSeries.{u_1} (A : Type u_1) [CommRing A] [Algebra ℚ A] : PowerSeries A
--|   The exponential generating function for the Bernoulli numbers `bernoulli n`.
-- total

/-! ## Tags of operations not declared in this module -/
