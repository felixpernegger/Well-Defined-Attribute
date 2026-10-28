import Mathlib.Algebra.Lie.Nilpotent
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.GCDMonoid.Finset
import WellDefinedMathlibNew.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Round
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedMathlibNew.Mathlib.Data.Matrix.Basis
import WellDefinedMathlibNew.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlibNew.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Jacobson.Radical
import WellDefinedMathlibNew.Mathlib.RingTheory.Localization.FractionRing
import WellDefinedMathlibNew.Mathlib.RingTheory.Multiplicity
import WellDefinedMathlibNew.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.Algebra.Lie.Nilpotent`

Mirror of `Mathlib.Algebra.Lie.Nilpotent` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Lie.Nilpotent`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined trusted (L M : Type*) [LieRing L] [AddCommGroup M] [LieRingModule L M] :
    LieModule.nilpotencyLength L M if LieModule.IsNilpotent L M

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
