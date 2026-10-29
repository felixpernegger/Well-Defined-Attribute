module

public import Mathlib.Data.Finset.Range
import all Mathlib.Data.Finset.Range
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Dedup

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Range`

Mirror of `Mathlib.Data.Finset.Range` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Range`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.range (n : ℕ) : Finset ℕ
--|   `range n` is the set of natural numbers less than `n`.
-- total

--| def notMemRangeEquiv (k : ℕ) : { n // n ∉ Finset.range k } ≃ ℕ
--|   Equivalence between the set of natural numbers which are `≥ k` and `ℕ`, given by `n → n - k`.
-- total

/-! ## Tags of operations not declared in this module -/
