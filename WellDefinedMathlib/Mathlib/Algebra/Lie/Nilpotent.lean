module

public import Mathlib.Algebra.Lie.Nilpotent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.RingTheory.Localization.FractionRing
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.Algebra.Lie.Nilpotent`

The tags that can first be stated in `Mathlib.Algebra.Lie.Nilpotent` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def LieModule.nilpotencyLength.{v, w} (L : Type v) (M : Type w) [LieRing L]
--|    [AddCommGroup M] [LieRingModule L M] : ℕ
--|   Given a nilpotent Lie module `M` with lower central series `M = C₀ ≥ C₁ ≥ ⋯ ≥ Cₖ = ⊥`, this is
--|   the natural number `k` (the number of inclusions).
--|
--|   For a non-nilpotent module, we use the junk value 0.
declare_well_defined (L M : Type*) [LieRing L] [AddCommGroup M] [LieRingModule L M] :
    LieModule.nilpotencyLength L M if LieModule.IsNilpotent L M by
  · exact h_wd.nilpotent_int

--| def LieModule.lowerCentralSeriesLast.{u, v, w} (R : Type u) (L : Type v) (M : Type w)
--|    [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
--|    [LieRingModule L M] : LieSubmodule R L M
--|   Given a non-trivial nilpotent Lie module `M` with lower central series `M = C₀ ≥ C₁ ≥ ⋯ ≥ Cₖ =
--|   ⊥`, this is the `k-1`th term in the lower central series (the last non-trivial term).
--|
--|   For a trivial or non-nilpotent module, this is the bottom submodule, `⊥`.
-- Questionable: `⊥` for non-nilpotent modules is documented, but there
-- is no last non-trivial term then (as for `nilpotencyLength`).
declare_well_defined (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M]
    [Module R M] [LieRingModule L M] :
    LieModule.lowerCentralSeriesLast R L M if LieModule.IsNilpotent L M

/-! ## Tags of operations not declared in this module -/
