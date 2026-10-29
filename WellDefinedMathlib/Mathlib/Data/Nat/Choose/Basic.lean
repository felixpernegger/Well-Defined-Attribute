module

public import Mathlib.Data.Nat.Choose.Basic
import all Mathlib.Data.Nat.Choose.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorial.Basic
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Choose.Basic`

Mirror of `Mathlib.Data.Nat.Choose.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.Choose.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.choose : ℕ → ℕ → ℕ
--|   `choose n k` is the number of `k`-element subsets in an `n`-element set. Also known as
--|   binomial coefficients. For the fact that this is the number of `k`-element-subsets of an
--|   `n`-element set, see `Finset.card_powersetCard`.
-- total

--| def Nat.fast_choose (n k : ℕ) : ℕ
--|   A faster implementation of `choose`, to be used during bytecode evaluation and in compiled
--|   code.
-- total

--| def Nat.multichoose : ℕ → ℕ → ℕ
--|   `multichoose n k` is the number of multisets of cardinality `k` from a type of cardinality
--|   `n`.
-- total

/-! ## Tags of operations not declared in this module -/
