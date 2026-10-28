import Mathlib.LinearAlgebra.AffineSpace.Dimension
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.GCDMonoid.Finset
import WellDefinedOldMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedOldMathlib.Mathlib.Data.Matrix.Basis
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedOldMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.AffineSpace.Dimension`

Mirror of `Mathlib.LinearAlgebra.AffineSpace.Dimension` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.AffineSpace.Dimension`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def AffineSubspace.dim.{u, v, a} {R : Type u} {V : Type v} {A : Type a} [AddCommGroup V]
--|    [AddTorsor V A] [Ring R] [Module R V] (s : AffineSubspace R A) :
--|    WithBot Cardinal.{v}
--|   The dimension of `s` is equal to `⊥` if `s = ⊥`, and otherwise it is equal to the dimension of
--|   `s` interpreted as a linear space.
-- `⊥` for the empty subspace, as documented: an honest value.
-- total

--| def AffineSubspace.finDim.{u, v, a} {R : Type u} {V : Type v} {A : Type a}
--|    [AddCommGroup V] [AddTorsor V A] [Ring R] [Module R V] (s : AffineSubspace R A) :
--|    WithBot ℕ
--|   The dimension of `s` is equal to `⊥` if `s = ⊥`, and otherwise it is equal to the finite
--|   dimension of `s` interpreted as a linear space. Note that this inherits `Module.finrank`s junk
--|   value: `AffineSubspace.finDim s = 0` for infinite dimensional subspaces.
-- The condition is phrased via `Module.rank` (exactly where `finrank` is honest) rather than
-- `Module.Finite`, since `R` is an arbitrary ring. For `s = ⊥` it holds trivially and the value `⊥`
-- is honest.
declare_well_defined {R V A : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V A]
    (s : AffineSubspace R A) :
    s.finDim if Module.rank R s.direction < Cardinal.aleph0

/-! ## Tags of operations not declared in this module -/
