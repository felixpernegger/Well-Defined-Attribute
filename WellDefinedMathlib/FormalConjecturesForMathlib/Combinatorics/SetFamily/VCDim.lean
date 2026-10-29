module

public import FormalConjecturesForMathlib.Combinatorics.SetFamily.VCDim
import all FormalConjecturesForMathlib.Combinatorics.SetFamily.VCDim
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SetFamily.VCDim`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SetFamily.VCDim` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SetFamily.VCDim`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Shatters.{u_1} {α : Type u_1} (𝒜 : Set (Set α)) (A : Set α) : Prop
--|   A set family `𝒜` shatters a set `A` if restricting `𝒜` to `A` gives rise to all subsets of
--|   `A`.
-- total

--| def HasVCDimAtMost.{u_1} {α : Type u_1} (𝒜 : Set (Set α)) (d : ℕ) : Prop
--|   A set family `𝒜` has VC dimension at most `d` if there are no families `x` of elements indexed
--|   by `[d + 1]` and `A` of sets of `𝒜` indexed by `2^[d + 1]` such that `x i ∈ A s ↔ i ∈ s` for
--|   all `i ∈ [d + 1], s ⊆ [d + 1]`.
-- total

/-! ## Tags of operations not declared in this module -/
