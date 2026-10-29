module

public import Mathlib.Data.Finset.Card
import all Mathlib.Data.Finset.Card
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Card`

Mirror of `Mathlib.Data.Finset.Card` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Card`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.card.{u_1} {α : Type u_1} (s : Finset α) : ℕ
--|   `s.card` is the number of elements of `s`, aka its cardinality.
--|
--|   The notation `#s` can be accessed in the `Finset` locale.
-- total

--| def Finset.strongInduction.{u_1, u_3} {α : Type u_1} {p : Finset α → Sort u_3}
--|    (H : (s : Finset α) → ((t : Finset α) → t ⊂ s → p t) → p s) (s : Finset α) : p s
--|   Suppose that, given objects defined on all strict subsets of any finset `s`, one knows how to
--|   define an object on `s`. Then one can inductively define an object on all finsets, starting
--|   from the empty set and iterating. This can be used either to define data, or to prove
--|   properties.
-- total

--| def Finset.strongInductionOn.{u_1, u_3} {α : Type u_1} {p : Finset α → Sort u_3}
--|    (s : Finset α) : ((s : Finset α) → ((t : Finset α) → t ⊂ s → p t) → p s) → p s
--|   Analogue of `strongInduction` with order of arguments swapped.
-- total

--| def Finset.strongDownwardInduction.{u_1, u_3} {α : Type u_1} {p : Finset α → Sort u_3}
--|    {n : ℕ}
--|    (H :
--|      (t₁ : Finset α) →
--|        ({t₂ : Finset α} → t₂.card ≤ n → t₁ ⊂ t₂ → p t₂) → t₁.card ≤ n → p t₁)
--|    (s : Finset α) : s.card ≤ n → p s
--|   Suppose that, given that `p t` can be defined on all supersets of `s` of cardinality less than
--|   `n`, one knows how to define `p s`. Then one can inductively define `p s` for all finsets `s`
--|   of cardinality less than `n`, starting from finsets of card `n` and iterating. This can be
--|   used either to define data, or to prove properties.
-- total

--| def Finset.strongDownwardInductionOn.{u_1, u_3} {α : Type u_1} {n : ℕ}
--|    {p : Finset α → Sort u_3} (s : Finset α)
--|    (H :
--|      (t₁ : Finset α) →
--|        ({t₂ : Finset α} → t₂.card ≤ n → t₁ ⊂ t₂ → p t₂) → t₁.card ≤ n → p t₁) :
--|    s.card ≤ n → p s
--|   Analogue of `strongDownwardInduction` with order of arguments swapped.
-- total

/-! ## Tags of operations not declared in this module -/
