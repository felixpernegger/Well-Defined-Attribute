module

public import Mathlib.Data.Rat.Init
import all Mathlib.Data.Rat.Init
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Data.Rat.Init`

Mirror of `Mathlib.Data.Rat.Init` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Rat.Init`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def NNRat : Type
--|   Nonnegative rational numbers.
-- total

--| instance NNRat.instNNRatCast : NNRatCast ℚ≥0

--| def NNRat.cast.{u_1} {K : Type u_1} [NNRatCast K] : ℚ≥0 → K
--|   Canonical homomorphism from `ℚ≥0` to a division semiring `K`.
--|
--|   This is just the bare function in order to aid in creating instances of `DivisionSemiring`.
-- total

--| instance NNRatCast.toCoeTail.{u_1} {K : Type u_1} [NNRatCast K] : CoeTail ℚ≥0 K

--| instance NNRatCast.toCoeHTCT.{u_1} {K : Type u_1} [NNRatCast K] : CoeHTCT ℚ≥0 K

--| instance Rat.instNNRatCast : NNRatCast ℚ

--| def NNRat.num (q : ℚ≥0) : ℕ
--|   The numerator of a nonnegative rational.
-- total

--| def NNRat.den (q : ℚ≥0) : ℕ
--|   The denominator of a nonnegative rational.
-- total

/-! ## Tags of operations not declared in this module -/
