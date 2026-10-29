module

public import FormalConjecturesForMathlib.NumberTheory.SierpinskiNumber
import all FormalConjecturesForMathlib.NumberTheory.SierpinskiNumber
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Data.Nat.Prime.Composite

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.SierpinskiNumber`

Mirror of `FormalConjecturesForMathlib.NumberTheory.SierpinskiNumber` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.SierpinskiNumber`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.IsSierpinskiNumber (k : ℕ) : Prop
--|   A positive odd integer $k$ is a [Sierpiński
--|   number](https://en.wikipedia.org/wiki/Sierpi%C5%84ski_number) if $k \cdot 2^n + 1$ is
--|   composite for all natural numbers $n$. In other words, every member of the set $\{k \cdot 2^n
--|   + 1 : n \in \mathbb{N}\}$ is composite.
-- total

/-! ## Tags of operations not declared in this module -/
