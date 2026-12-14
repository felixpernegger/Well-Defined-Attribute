module

public import LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width`

The tags that can first be stated in `LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def PartialOrder.width.{u} {P : Type u} [PartialOrder P] (S : Finset P) : ℕ
-- The largest antichain in `S`: `findGreatest` up to `S.card`, which bounds every antichain of `S`
-- (`width_spec`), and the empty antichain gives `0`.
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {P : Type*} [PartialOrder P] (S : Finset P) : PartialOrder.width S if
    [] by
  · exact ⟨0, Nat.zero_le _, ∅, by simp, by simp, by simp⟩

/-! ## Tags of operations not declared in this module -/
