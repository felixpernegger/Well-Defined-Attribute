import Mathlib.Combinatorics.Configuration
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlibNew.Mathlib.CategoryTheory.ConcreteCategory.Forget
import WellDefinedMathlibNew.Mathlib.CategoryTheory.Limits.Shapes.Products
import WellDefinedMathlibNew.Mathlib.Data.Nat.Totient
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import WellDefinedMathlibNew.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Combinatorics.Configuration`

Mirror of `Mathlib.Combinatorics.Configuration` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.Configuration`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined trusted (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L] :
  Configuration.ProjectivePlane.order P L if Finite L

--| instance Configuration.ofField.instMembershipProjectivizationForallFinOfNatNat.{u_3}
--|    {K : Type u_3} [Field K] :
--|    Membership (Projectivization K (Fin 3 → K)) (Projectivization K (Fin 3 → K))

--| instance Configuration.ofField.instProjectivePlaneProjectivizationForallFinOfNatNatOfDecidableEq.{u_3}
--|    {K : Type u_3} [Field K] [DecidableEq K] :
--|    Configuration.ProjectivePlane (Projectivization K (Fin 3 → K))
--|      (Projectivization K (Fin 3 → K))

/-! ## Tags of operations not declared in this module -/
