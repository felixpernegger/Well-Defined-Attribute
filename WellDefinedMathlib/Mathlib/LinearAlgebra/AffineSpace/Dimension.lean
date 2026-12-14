module

public import Mathlib.LinearAlgebra.AffineSpace.Dimension
import all Mathlib.LinearAlgebra.AffineSpace.Dimension
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.AffineSpace.Dimension`

The tags that can first be stated in `Mathlib.LinearAlgebra.AffineSpace.Dimension` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
