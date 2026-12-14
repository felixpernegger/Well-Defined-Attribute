module

public import Mathlib.Combinatorics.Configuration
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import WellDefinedMathlib.Mathlib.RingTheory.Localization.FractionRing
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Configuration`

The tags that can first be stated in `Mathlib.Combinatorics.Configuration` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Configuration.lineCount.{u_1, u_2} {P : Type u_1} (L : Type u_2) [Membership P L]
--|    (p : P) : ℕ
--|   Number of points on a given line.
-- `Nat.card`: junk `0` for infinitely many lines through `p`.
declare_well_defined {P : Type*} (L : Type*) [Membership P L] (p : P) :
  Configuration.lineCount L p if Finite {l : L // p ∈ l}

--| def Configuration.pointCount.{u_1, u_2} (P : Type u_1) {L : Type u_2} [Membership P L]
--|    (l : L) : ℕ
--|   Number of lines through a given point.
-- `Nat.card`: junk `0` for infinitely many points on `l`.
declare_well_defined {L : Type*} (P : Type*) [Membership P L] (l : L) :
  Configuration.pointCount P l if Finite {p : P // p ∈ l}

--| def Configuration.ProjectivePlane.order.{u_1, u_2} (P : Type u_1) (L : Type u_2)
--|    [Membership P L] [Configuration.ProjectivePlane P L] : ℕ
--|   The order of a projective plane is one less than the number of lines through an arbitrary
--|   point. Equivalently, it is one less than the number of points on an arbitrary line.
-- `lineCount - 1` at a chosen point: the `Nat.card` junk `0 - 1 = 0` for infinite planes.
declare_well_defined (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L] :
  Configuration.ProjectivePlane.order P L if Finite L by
  · exact Subtype.finite
  · -- Every point `p` has a line through it: the one through `p` and another point.
    have key : ∀ p : P, 1 ≤ Configuration.lineCount L p := by
      intro p
      obtain ⟨p₁, p₂, -, -, l₂, -, h₁, -, -, h₂, -⟩ :=
        Configuration.ProjectivePlane.exists_config (P := P) (L := L)
      obtain ⟨q, hq⟩ : ∃ q, q ≠ p := by
        by_cases h : p = p₁
        · exact ⟨p₂, fun e => h₁ (by rw [← h, ← e]; exact h₂)⟩
        · exact ⟨p₁, Ne.symm h⟩
      have : Nonempty {l : L // p ∈ l} :=
        ⟨⟨_, (Configuration.HasLines.mkLine_ax hq).2⟩⟩
      exact Nat.card_pos
    exact key _

/-! ## Tags of operations not declared in this module -/
