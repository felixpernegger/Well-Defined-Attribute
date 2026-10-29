module

public import Mathlib.LinearAlgebra.RootSystem.Defs
import all Mathlib.LinearAlgebra.RootSystem.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.Data.Nat.Totient
public import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.RootSystem.Defs`

Mirror of `Mathlib.LinearAlgebra.RootSystem.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.RootSystem.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev RootDatum.{u_1, u_5, u_6} (ι : Type u_1) (X₁ : Type u_5) (X₂ : Type u_6)
--|    [AddCommGroup X₁] [AddCommGroup X₂] : Type (max (max u_1 u_5) u_6)
--|   A root datum is a root pairing with coefficients in the integers and for which the root and
--|   coroot spaces are finitely-generated free Abelian groups.
--|
--|   Note that the latter assumptions `[Finite ℤ X₁] [Finite ℤ X₂]` should be supplied as mixins,
--|   and that freeness follows automatically since two finitely-generated Abelian groups in perfect
--|   pairing are necessarily free. Moreover Lean knows this, e.g., via
--|   `PerfectPairing.reflexive_left`, `IsReflexive.to_isTorsionFree`,
--|   `Module.free_of_finite_type_torsion_free'`.
-- total

--| def RootPairing.flip.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2} {M : Type u_3}
--|    {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
--|    [Module R N] (P : RootPairing ι R M N) : RootPairing ι R N M
--|   If we interchange the roles of `M` and `N`, we still have a root pairing.
-- total

--| def RootPairing.flipEquiv.{u_1, u_2, u_3, u_4} (ι : Type u_1) (R : Type u_2)
--|    (M : Type u_3) (N : Type u_4) [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] : RootPairing ι R N M ≃ RootPairing ι R M N
--|   `RootPairing.flip` as an equivalence.
-- total

--| abbrev RootPairing.root'.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2} {M : Type u_3}
--|    {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
--|    [Module R N] (P : RootPairing ι R M N) (i : ι) : Module.Dual R N
--|   Roots written as functionals on the coweight space.
-- total

--| abbrev RootPairing.coroot'.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2} {M : Type u_3}
--|    {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
--|    [Module R N] (P : RootPairing ι R M N) (i : ι) : Module.Dual R M
--|   Coroots written as functionals on the weight space.
-- total

--| def RootPairing.pairing.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2} {M : Type u_3}
--|    {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
--|    [Module R N] (P : RootPairing ι R M N) (i j : ι) : R
--|   This is the pairing between roots and coroots.
-- The honest pairing of a root with a coroot; `pairing_eq_zero_of_add_notMem_of_sub_notMem` is a
-- theorem about root strings, not a junk value.
-- total

--| def RootPairing.reflection.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) : M ≃ₗ[R] M
--|   The reflection associated to a root.
-- total

--| def RootPairing.coreflection.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) : N ≃ₗ[R] N
--|   The reflection associated to a coroot.
-- total

--| def RootPairing.indexNeg.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2} {M : Type u_3}
--|    {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
--|    [Module R N] (P : RootPairing ι R M N) : InvolutiveNeg ι
--|   The indexing set of a root pairing carries an involutive negation, corresponding to the
--|   negation of a root / coroot.
-- total

--| def RootPairing.coxeterWeight.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i j : ι) : R
--|   The Coxeter Weight of a pair gives the weight of an edge in a Coxeter diagram, when it is
--|   finite.  It is `4 cos² θ`, where `θ` describes the dihedral angle between hyperplanes.
-- total

--| def RootPairing.IsOrthogonal.{u_1, u_2, u_3, u_4} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i j : ι) : Prop
--|   Two roots are orthogonal when they are fixed by each others' reflections.
-- total

--| def RootPairing.map.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {ι : Type u_1} {R : Type u_2}
--|    {M : Type u_3} {N : Type u_4} [CommRing R] [AddCommGroup M] [Module R M]
--|    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {ι₂ : Type u_5}
--|    {M₂ : Type u_6} {N₂ : Type u_7} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
--|    [Module R N₂] (e : ι ≃ ι₂) (f : M ≃ₗ[R] M₂) (g : N ≃ₗ[R] N₂) :
--|    RootPairing ι₂ R M₂ N₂
--|   Push forward a root pairing along linear equivalences, also reindexing the (co)roots.
-- total

/-! ## Tags of operations not declared in this module -/
