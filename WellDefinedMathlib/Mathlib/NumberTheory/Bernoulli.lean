module

public import Mathlib.NumberTheory.Bernoulli
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.HasseDeriv
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Mathlib.FieldTheory.Minpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.NumberTheory.Padics.PadicNorm
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Derivative
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Inverse
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Bernoulli`

Mirror of `Mathlib.NumberTheory.Bernoulli` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Bernoulli`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
