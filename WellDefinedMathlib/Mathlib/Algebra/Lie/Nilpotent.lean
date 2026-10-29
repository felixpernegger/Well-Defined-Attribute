module

public import Mathlib.Algebra.Lie.Nilpotent
import all Mathlib.Algebra.Lie.Nilpotent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Jacobson.Radical
public import WellDefinedMathlib.Mathlib.RingTheory.Localization.FractionRing
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.Algebra.Lie.Nilpotent`

Mirror of `Mathlib.Algebra.Lie.Nilpotent` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Lie.Nilpotent`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def LieSubmodule.lcs.{u, v, w} {R : Type u} {L : Type v} {M : Type w} [CommRing R]
--|    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
--|    (k : ℕ) : LieSubmodule R L M → LieSubmodule R L M
--|   A generalisation of the lower central series. The zeroth term is a specified Lie submodule of
--|   a Lie module. In the case when we specify the top ideal `⊤` of the Lie algebra, regarded as a
--|   Lie module over itself, we get the usual lower central series of a Lie algebra.
--|
--|   It can be more convenient to work with this generalisation when considering the lower central
--|   series of a Lie submodule, regarded as a Lie module in its own right, since it provides a
--|   type-theoretic expression of the fact that the terms of the Lie submodule's lower central
--|   …
-- total

--| def LieModule.lowerCentralSeries.{u, v, w} (R : Type u) (L : Type v) (M : Type w)
--|    [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
--|    [LieRingModule L M] (k : ℕ) : LieSubmodule R L M
--|   The lower central series of Lie submodules of a Lie module.
-- total

--| def LieModule.nilpotencyLength.{v, w} (L : Type v) (M : Type w) [LieRing L]
--|    [AddCommGroup M] [LieRingModule L M] : ℕ
--|   Given a nilpotent Lie module `M` with lower central series `M = C₀ ≥ C₁ ≥ ⋯ ≥ Cₖ = ⊥`, this is
--|   the natural number `k` (the number of inclusions).
--|
--|   For a non-nilpotent module, we use the junk value 0.
declare_well_defined (L M : Type*) [LieRing L] [AddCommGroup M] [LieRingModule L M] :
    LieModule.nilpotencyLength L M if LieModule.IsNilpotent L M by
  · exact h_wd.nilpotent_int
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩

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

--| def LieSubmodule.ucs.{u, v, w} {R : Type u} {L : Type v} {M : Type w} [CommRing R]
--|    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
--|    [LieModule R L M] (k : ℕ) : LieSubmodule R L M → LieSubmodule R L M
--|   The upper (aka ascending) central series.
--|
--|   See also `LieSubmodule.lcs`.
-- total

--| def LieModule.maxNilpotentSubmodule.{u, v, w} (R : Type u) (L : Type v) (M : Type w)
--|    [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M] :
--|    LieSubmodule R L M
--|   The max nilpotent submodule is the `sSup` of all nilpotent submodules.
-- Documented as the `sSup` of all nilpotent submodules.
-- total

--| abbrev LieRing.IsNilpotent.{v} (L : Type v) [LieRing L] : Prop
--|   We say a Lie ring is nilpotent when it is nilpotent as a Lie module over itself via the
--|   adjoint representation.
-- total

--| def LieIdeal.lcs.{u_1, u_2, u_3} {R : Type u_1} {L : Type u_2} [CommRing R] [LieRing L]
--|    [LieAlgebra R L] (I : LieIdeal R L) (M : Type u_3) [AddCommGroup M] [Module R M]
--|    [LieRingModule L M] (k : ℕ) : LieSubmodule R L M
--|   Given a Lie module `M` over a Lie algebra `L` together with an ideal `I` of `L`, this is the
--|   lower central series of `M` as an `I`-module. The advantage of using this definition instead
--|   of `LieModule.lowerCentralSeries R I M` is that its terms are Lie submodules of `M` as an
--|   `L`-module, rather than just as an `I`-module.
--|
--|   See also `LieIdeal.coe_lcs_eq`.
-- total

--| def LieAlgebra.maxNilpotentIdeal.{u, v} (R : Type u) (L : Type v) [CommRing R] [LieRing L]
--|    [LieAlgebra R L] : LieSubmodule R L L
--|   The max nilpotent ideal of a Lie algebra. It is defined as the max nilpotent Lie submodule of
--|   `L` under the adjoint action.
-- Documented as `maxNilpotentSubmodule R L L`.
-- total

/-! ## Tags of operations not declared in this module -/
