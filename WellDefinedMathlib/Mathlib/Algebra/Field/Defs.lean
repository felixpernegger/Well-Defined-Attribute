module

public import Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Rat.Init

/-!
# Well-definedness tags for `Mathlib.Algebra.Field.Defs`

Mirror of `Mathlib.Algebra.Field.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Field.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def NNRat.castRec.{u_1} {K : Type u_1} [NatCast K] [Div K] (q : ℚ≥0) : K
--|   The default definition of the coercion `ℚ≥0 → K` for a division semiring `K`.
--|
--|   `↑q : K` is defined as `(q.num : K) / (q.den : K)`.
--|
--|   Do not use this directly (instances of `DivisionSemiring` are allowed to override that default
--|   for better definitional properties). Instead, use the coercion.
-- skip: default value of the `NNRatCast` field (docstring: do not use directly)

--| def Rat.castRec.{u_1} {K : Type u_1} [NatCast K] [IntCast K] [Div K] (q : ℚ) : K
--|   The default definition of the coercion `ℚ → K` for a division ring `K`.
--|
--|   `↑q : K` is defined as `(q.num : K) / (q.den : K)`.
--|
--|   Do not use this directly (instances of `DivisionRing` are allowed to override that default for
--|   better definitional properties). Instead, use the coercion.
-- skip: default value of the `RatCast` field (docstring: do not use directly)

--| instance DivisionRing.toDivisionSemiring.{u_1} {K : Type u_1} [DivisionRing K] :
--|    DivisionSemiring K

--| instance Field.toSemifield.{u_1} {K : Type u_1} [Field K] : Semifield K

--| instance NNRat.smulDivisionSemiring.{u_1} {K : Type u_1} [DivisionSemiring K] : SMul ℚ≥0 K

--| instance Rat.smulDivisionRing.{u_1} {K : Type u_1} [DivisionRing K] : SMul ℚ K

/-! ## Tags of operations not declared in this module -/

-- Stated for `GroupWithZero` (`0⁻¹ = 0`, `a / 0 = 0`), so that semifields (`ℚ≥0`), division
-- semirings and groups with zero are covered, not only division rings; a group is total. Their
-- home is `Mathlib.Algebra.GroupWithZero.Defs`, which is not mirrored yet.
-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [GroupWithZero α] (a b : α) : a / b if [b ≠ 0]

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [GroupWithZero α] (a : α) : a⁻¹ if [a ≠ 0]

-- `0 ^ k = 0⁻¹ ^ (-k) = 0` for negative `k`.
-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [GroupWithZero α] (a : α) (k : ℤ) :
  a ^ k if a = 0 → 0 ≤ k
