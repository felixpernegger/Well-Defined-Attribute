import FormalConjecturesForMathlib.Computability.Primrec
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.Fintype.Card
import WellDefinedMathlib.Mathlib.Data.Nat.Bits
import WellDefinedMathlib.Mathlib.Data.PNat.Notation
import WellDefinedMathlib.Mathlib.Order.SetNotation
import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Computability.Primrec`

Mirror of `FormalConjecturesForMathlib.Computability.Primrec` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Computability.Primrec`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Primcodable.ofLeftInverse.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Primcodable α]
--|    (f : β → α) (finv : α → β) (linv : ∀ (b : β), finv (f b) = b)
--|    (hf : Primrec fun a ↦ f (finv a)) : Primcodable β
--|   If `f : β → α` has a left inverse `finv` such that `f ∘ finv` is primitive recursive, then `β`
--|   is `Primcodable`, with `b` encoded as `Encodable.encode (f b)`.
-- Proof arguments guard the domain.
-- total

/-! ## Tags of operations not declared in this module -/
