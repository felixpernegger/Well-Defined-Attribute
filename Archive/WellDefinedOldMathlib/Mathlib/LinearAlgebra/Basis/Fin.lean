import Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Basis.Fin`

Mirror of `Mathlib.LinearAlgebra.Basis.Fin` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Basis.Fin`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Module.Basis.mkFinCons.{u_3, u_5} {R : Type u_3} {M : Type u_5} [Ring R]
--|    [AddCommGroup M] [Module R M] {n : ℕ} {N : Submodule R M} (y : M)
--|    (b : Module.Basis (Fin n) R ↥N) (hli : ∀ (c : R), ∀ x ∈ N, c • y + x = 0 → c = 0)
--|    (hsp : ∀ (z : M), ∃ c, z + c • y ∈ N) : Module.Basis (Fin (n + 1)) R M
--|   Let `b` be a basis for a submodule `N` of `M`. If `y : M` is linear independent of `N` and `y`
--|   and `N` together span the whole of `M`, then there is a basis for `M` whose basis vectors are
--|   given by `Fin.cons y b`.
-- total

--| def Module.Basis.mkFinConsOfLE.{u_3, u_5} {R : Type u_3} {M : Type u_5} [Ring R]
--|    [AddCommGroup M] [Module R M] {n : ℕ} {N O : Submodule R M} (y : M) (yO : y ∈ O)
--|    (b : Module.Basis (Fin n) R ↥N) (hNO : N ≤ O)
--|    (hli : ∀ (c : R), ∀ x ∈ N, c • y + x = 0 → c = 0)
--|    (hsp : ∀ z ∈ O, ∃ c, z + c • y ∈ N) : Module.Basis (Fin (n + 1)) R ↥O
--|   Let `b` be a basis for a submodule `N ≤ O`. If `y ∈ O` is linear independent of `N` and `y`
--|   and `N` together span the whole of `O`, then there is a basis for `O` whose basis vectors are
--|   given by `Fin.cons y b`.
-- total

--| def Module.Basis.mkFinSnoc.{u_3, u_5} {R : Type u_3} {M : Type u_5} [Ring R]
--|    [AddCommGroup M] [Module R M] {n : ℕ} {N : Submodule R M}
--|    (b : Module.Basis (Fin n) R ↥N) (y : M)
--|    (hli : ∀ (c : R), ∀ x ∈ N, c • y + x = 0 → c = 0)
--|    (hsp : ∀ (z : M), ∃ c, z + c • y ∈ N) : Module.Basis (Fin (n + 1)) R M
--|   Let `b` be a basis for a submodule `N` of `M`. If `y : M` is linear independent of `N` and `y`
--|   and `N` together span the whole of `M`, then there is a basis for `M` whose basis vectors are
--|   given by `Fin.snoc b y`.
-- total

--| def Module.Basis.mkFinSnocOfLE.{u_3, u_5} {R : Type u_3} {M : Type u_5} [Ring R]
--|    [AddCommGroup M] [Module R M] {n : ℕ} {N O : Submodule R M}
--|    (b : Module.Basis (Fin n) R ↥N) (hNO : N ≤ O) (y : M) (yO : y ∈ O)
--|    (hli : ∀ (c : R), ∀ x ∈ N, c • y + x = 0 → c = 0)
--|    (hsp : ∀ z ∈ O, ∃ c, z + c • y ∈ N) : Module.Basis (Fin (n + 1)) R ↥O
--|   Let `b` be a basis for a submodule `N ≤ O`. If `y ∈ O` is linear independent of `N` and `y`
--|   and `N` together span the whole of `O`, then there is a basis for `O` whose basis vectors are
--|   given by `Fin.snoc b y`.
-- total

--| def Module.Basis.finTwoProd.{u_7} (R : Type u_7) [Semiring R] :
--|    Module.Basis (Fin 2) R (R × R)
--|   The basis of `R × R` given by the two vectors `(1, 0)` and `(0, 1)`.
-- total

/-! ## Tags of operations not declared in this module -/
