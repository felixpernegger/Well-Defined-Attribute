import FormalConjecturesForMathlib.NumberTheory.NumberField.FundamentalDiscriminant
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Nat.Bits
import WellDefinedOldMathlib.Mathlib.RingTheory.Multiplicity
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.NumberField.FundamentalDiscriminant`

Mirror of `FormalConjecturesForMathlib.NumberTheory.NumberField.FundamentalDiscriminant` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.NumberField.FundamentalDiscriminant`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def NumberField.IsFundamentalDiscr (D : ℤ) : Prop
--|   Fundamental discriminants are those integers `D` that appear as discriminants of quadratic
--|   fields.
--|
--|   `D` is a fundamental discriminant if it is either of the form `4m` for `m` congruent to `2` or
--|   `3` mod `4` squarefree, or if it congruent to `1` mod `4` and squarefree.
-- total

/-! ## Tags of operations not declared in this module -/
