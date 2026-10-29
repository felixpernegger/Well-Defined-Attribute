module

public import Mathlib.NumberTheory.FactorisationProperties
import all Mathlib.NumberTheory.FactorisationProperties
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.NumberTheory.Divisors

/-!
# Well-definedness tags for `Mathlib.NumberTheory.FactorisationProperties`

Mirror of `Mathlib.NumberTheory.FactorisationProperties` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.FactorisationProperties`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.Abundant (n : ℕ) : Prop
--|   `n : ℕ` is _abundant_ if the sum of the proper divisors of `n` is greater than `n`.
declare_well_defined (n : ℕ) : Nat.Abundant n if n ≠ 0

--| def Nat.Deficient (n : ℕ) : Prop
--|   `n : ℕ` is _deficient_ if the sum of the proper divisors of `n` is less than `n`.
-- Questionable: as `Nat.Abundant`: `properDivisors 0 = ∅`; `Nat.Deficient 0` is
-- false, not junk (open design question for predicates).
declare_well_defined (n : ℕ) : Nat.Deficient n if n ≠ 0

--| def Nat.Pseudoperfect (n : ℕ) : Prop
--|   A positive natural number `n` is _pseudoperfect_ if there exists a subset of the proper
--|   divisors of `n` such that the sum of that subset is equal to `n`.
-- The conditions of these predicates are those of their bodies.
-- TODO: decide whether predicates should get conditions at all (`Nat.Abundant 0` is false, not
-- junk; see the open design questions in `Archive/AUDIT.md` §4).
declare_well_defined (n : ℕ) : Nat.Pseudoperfect n if []

--| def Nat.Weird (n : ℕ) : Prop
--|   `n : ℕ` is a _weird_ number if and only if it is abundant but not pseudoperfect.
declare_well_defined (n : ℕ) : Nat.Weird n if n ≠ 0

--| def Nat.abundancyIndex (n : ℕ) : ℚ
--|   `abundancyIndex n` is the sum of the divisors of `n` divided by `n`.
-- `abundancyIndex 0 = 0 / 0 = 0`.
declare_well_defined (n : ℕ) : Nat.abundancyIndex n if n ≠ 0 by
  · exact_mod_cast h_wd

/-! ## Tags of operations not declared in this module -/
