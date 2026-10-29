module

public import FormalConjecturesForMathlib.NumberTheory.WieferichPrime
import all FormalConjecturesForMathlib.NumberTheory.WieferichPrime
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.WieferichPrime`

Mirror of `FormalConjecturesForMathlib.NumberTheory.WieferichPrime` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.WieferichPrime`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev IsWieferichPrime (p : ℕ) : Prop
--|   **Wieferich prime** A Wieferich prime is a prime $p$ with $2^{p-1} \equiv 1 \pmod{p^2}$, i.e.
--|   a Wieferich prime to base $2$.
-- Base `2 ≠ 0`, so the truncated subtraction is harmless.
-- total

--| abbrev IsMirimanoffPrime (p : ℕ) : Prop
--|   **Mirimanoff prime** A Mirimanoff prime is a prime $p$ with $3^{p-1} \equiv 1 \pmod{p^2}$,
--|   i.e. a Wieferich prime to base $3$. The name comes from Mirimanoff's 1910 result that a
--|   failure of the first case of Fermat's Last Theorem for the exponent $p$ forces this
--|   congruence.
-- Base `3 ≠ 0`, so the truncated subtraction is harmless.
-- total

/-! ## Tags of operations not declared in this module -/
