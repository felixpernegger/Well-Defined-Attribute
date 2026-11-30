module

public import Mathlib.Combinatorics.Configuration
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
public import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products
public import WellDefinedMathlib.Mathlib.Data.Nat.Totient
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.RingTheory.Localization.FractionRing
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Configuration`

Mirror of `Mathlib.Combinatorics.Configuration` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.Configuration`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Configuration.Dual.{u_1} (P : Type u_1) : Type u_1
--|   A type synonym.
-- total

--| instance Configuration.instFintypeDual.{u_1} (P : Type u_1) [h : Fintype P] :
--|    Fintype (Configuration.Dual P)

--| instance Configuration.instMembershipDual.{u_1, u_2} (P : Type u_1) (L : Type u_2)
--|    [Membership P L] : Membership (Configuration.Dual L) (Configuration.Dual P)

--| instance Configuration.Dual.hasLines.{u_1, u_2} (P : Type u_1) (L : Type u_2) [Membership P L]
--|    [Configuration.HasPoints P L] :
--|    Configuration.HasLines (Configuration.Dual L) (Configuration.Dual P)

--| instance Configuration.Dual.hasPoints.{u_1, u_2} (P : Type u_1) (L : Type u_2) [Membership P L]
--|    [Configuration.HasLines P L] :
--|    Configuration.HasPoints (Configuration.Dual L) (Configuration.Dual P)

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

--| def Configuration.HasLines.hasPoints.{u_1, u_2} {P : Type u_1} {L : Type u_2}
--|    [Membership P L] [Configuration.HasLines P L] [Fintype P] [Fintype L]
--|    (h : Fintype.card P = Fintype.card L) : Configuration.HasPoints P L
--|   If a nondegenerate configuration has a unique line through any two points, and if `|P| = |L|`,
--|   then there is a unique point on any two lines.
-- total

--| def Configuration.HasPoints.hasLines.{u_1, u_2} {P : Type u_1} {L : Type u_2}
--|    [Membership P L] [Configuration.HasPoints P L] [Fintype P] [Fintype L]
--|    (h : Fintype.card P = Fintype.card L) : Configuration.HasLines P L
--|   If a nondegenerate configuration has a unique point on any two lines, and if `|P| = |L|`, then
--|   there is a unique line through any two points.
-- total

--| instance Configuration.ProjectivePlane.instDual.{u_1, u_2} (P : Type u_1) (L : Type u_2)
--|    [Membership P L] [Configuration.ProjectivePlane P L] :
--|    Configuration.ProjectivePlane (Configuration.Dual L) (Configuration.Dual P)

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

--| instance Configuration.ofField.instMembershipProjectivizationForallFinOfNatNat.{u_3}
--|    {K : Type u_3} [Field K] :
--|    Membership (Projectivization K (Fin 3 → K)) (Projectivization K (Fin 3 → K))

--| instance Configuration.ofField.instProjectivePlaneProjectivizationForallFinOfNatNatOfDecidableEq.{u_3}
--|    {K : Type u_3} [Field K] [DecidableEq K] :
--|    Configuration.ProjectivePlane (Projectivization K (Fin 3 → K))
--|      (Projectivization K (Fin 3 → K))

/-! ## Tags of operations not declared in this module -/
