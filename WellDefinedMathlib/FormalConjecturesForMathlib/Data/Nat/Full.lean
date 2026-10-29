module

public import FormalConjecturesForMathlib.Data.Nat.Full
import all FormalConjecturesForMathlib.Data.Nat.Full
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.PrimeFin
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Nat.Full`

Mirror of `FormalConjecturesForMathlib.Data.Nat.Full` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `FormalConjecturesForMathlib.Data.Nat.Full`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.Full (k n : ℕ) : Prop
--|   A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of
--|   $n$, the $k$-th power $p^k$ also divides $n$.
-- total

--| abbrev Nat.Powerful : ℕ → Prop
--|   A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$
--|   where for every prime divisor $p$, $p^2$ divides $n$. Powerful numbers are also known as
--|   "squareful", "square-full", or "$2$-full".
-- total

/-! ## Tags of operations not declared in this module -/
