module

public import FormalConjecturesForMathlib.Combinatorics.Additive.VCDim
import all FormalConjecturesForMathlib.Combinatorics.Additive.VCDim
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SetFamily.VCDim
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Additive.VCDim`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Additive.VCDim` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Additive.VCDim`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HasMulVCDimAtMost.{u_1} {G : Type u_1} [CommGroup G] (A : Set G) (d : ℕ) : Prop
--|   A set `A` in an abelian group has VC dimension at most `d` iff one cannot find two sequences
--|   `x` and `y` of elements indexed by `[d + 1]` and `2 ^ [d + 1]` respectively such that `y s * x
--|   i ∈ A ↔ i ∈ s` for all `i ∈ [d + 1]`, `s ⊆ [d + 1]`.
-- total

--| def HasAddVCDimAtMost.{u_1} {G : Type u_1} [AddCommGroup G] (A : Set G) (d : ℕ) : Prop
--|   A set `A` in an abelian group has VC dimension at most `d` iff one cannot find two sequences
--|   `x` and `y` of elements indexed by `[d + 1]` and `2 ^ [d + 1]` respectively such that `y s + x
--|   i ∈ A ↔ i ∈ s` for all `i ∈ [d + 1]`, `s ⊆ [d + 1]`.
-- total

--| def HasMulVCNDimAtMost.{u_1} {G : Type u_1} [CommGroup G] (A : Set G) (n d : ℕ) : Prop
--|   A set `A` in an abelian group has VCₙ dimension at most `d` iff one cannot find two sequences
--|   `x` and `y` of elements indexed by `[n] × [d + 1]` and `2 ^ [d + 1]ⁿ` respectively such that
--|   `y s * ∏ k, x (k, i k) ∈ A ↔ i ∈ s` for all `i ∈ [d + 1]ⁿ`, `s ⊆ [d + 1]ⁿ`.
-- total

--| def HasAddVCNDimAtMost.{u_1} {G : Type u_1} [AddCommGroup G] (A : Set G) (n d : ℕ) : Prop
--|   A set `A` in an abelian group has VCₙ dimension at most `d` iff one cannot find two sequences
--|   `x` and `y` of elements indexed by `[n] × [d + 1]` and `2 ^ [d + 1]ⁿ` respectively such that
--|   `y s + ∑ k, x (k, i k) ∈ A ↔ i ∈ s` for all `i ∈ [d + 1]ⁿ`, `s ⊆ [d + 1]ⁿ`.
-- total

/-! ## Tags of operations not declared in this module -/
