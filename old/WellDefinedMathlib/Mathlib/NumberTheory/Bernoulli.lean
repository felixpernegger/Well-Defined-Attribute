import Mathlib.NumberTheory.Bernoulli
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Data.EReal.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Basic
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph
import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Bernoulli`

Mirror of `Mathlib.NumberTheory.Bernoulli` (see `old/scripts/mirror.py`). The imports and the `--|`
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
