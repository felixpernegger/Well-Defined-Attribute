module

public import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import all FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Algebra.Group.Indicator
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Additive.Convolution`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Additive.Convolution` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Additive.Convolution`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def AdditiveCombinatorics.sumConv.{u_1} {R : Type u_1} [Semiring R] (f g : ℕ → R)
--|    (n : ℕ) : R
--|   The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product. `(f ∗
--|   g) n = ∑_{a+b=n} f(a)g(b)`.
-- total

--| def AdditiveCombinatorics.sumRep (A : Set ℕ) : ℕ → ℕ
--|   The number of sum representations is the sum convolution of `A`'s indicator function with
--|   itself: $1_A\ast 1_A(n)$.
-- total

/-! ## Tags of operations not declared in this module -/
