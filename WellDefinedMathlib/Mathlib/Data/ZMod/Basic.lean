module

public import Mathlib.Data.ZMod.Basic
import all Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement

/-!
# Well-definedness tags for `Mathlib.Data.ZMod.Basic`

Mirror of `Mathlib.Data.ZMod.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.ZMod.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ZMod.finEquiv (n : ℕ) [NeZero n] : Fin n ≃+* ZMod n
--|   For non-zero `n : ℕ`, the ring `Fin n` is equivalent to `ZMod n`.
-- total

--| def ZMod.val {n : ℕ} : ZMod n → ℕ
--|   `val a` is a natural number defined as:
--|   - for `a : ZMod 0` it is the absolute value of `a`
--|   - for `a : ZMod n` with `0 < n` it is the least natural number in the equivalence class
--|
--|   See `ZMod.valMinAbs` for a variant that takes values in the integers.
-- Questionable: `val` on `ZMod 0 = ℤ` is documented as `Int.natAbs`, which is
-- not a representative of the class of a negative integer.
declare_well_defined {n : ℕ} (a : ZMod n) : a.val if n ≠ 0

--| def ZMod.cast.{u_1} {R : Type u_1} [AddGroupWithOne R] {n : ℕ} : ZMod n → R
--|   Cast an integer modulo `n` to another semiring. This function is a morphism if the
--|   characteristic of `R` divides `n`. See `ZMod.castHom` for a bundled version.
-- The representative `a.val` cast to `R`: meaningful in any `R` (casting to `ℤ` or `ℕ`
-- picks a representative); it is a morphism only if the characteristic of `R` divides `n`.
-- total

--| def ZMod.castHom.{u_2} {n m : ℕ} (h : m ∣ n) (R : Type u_2) [Ring R] [CharP R m] :
--|    ZMod n →+* R
--|   The canonical ring homomorphism from `ZMod n` to a ring of characteristic dividing `n`.
--|
--|   See also `ZMod.lift` for a generalized version working in `AddGroup`s.
-- total

--| def ZMod.ringEquiv.{u_1} {n : ℕ} (R : Type u_1) [Ring R] [CharP R n] [Fintype R]
--|    (h : Fintype.card R = n) : ZMod n ≃+* R
--|   The unique ring isomorphism between `ZMod n` and a ring `R` of characteristic `n` and
--|   cardinality `n`.
-- total

--| def ZMod.ringEquivOfPrime.{u_1} (R : Type u_1) [Ring R] [Fintype R] {p : ℕ}
--|    (hp : Nat.Prime p) (hR : Fintype.card R = p) : ZMod p ≃+* R
--|   The unique ring isomorphism between `ZMod p` and a ring `R` of cardinality a prime `p`.
--|
--|   If you need any property of this isomorphism, first of all use `ringEquivOfPrime_eq_ringEquiv`
--|   below (after `have : CharP R p := ...`) and deduce it by the results about `ZMod.ringEquiv`.
-- total

--| def ZMod.ringEquivCongr {m n : ℕ} (h : m = n) : ZMod m ≃+* ZMod n
--|   The identity between `ZMod m` and `ZMod n` when `m = n`, as a ring isomorphism.
-- total

--| def ZMod.inv (n : ℕ) : ZMod n → ZMod n
--|   The inversion on `ZMod n`. It is setup in such a way that `a * a⁻¹` is equal to `gcd a.val n`.
--|   In particular, if `a` is coprime to `n`, and hence a unit, `a * a⁻¹ = 1`.
-- As `a⁻¹` below: `a * a⁻¹ = gcd a.val n`, so the value is junk unless `a` is a unit.
declare_well_defined (n : ℕ) (a : ZMod n) : ZMod.inv n a if IsUnit a

--| instance ZMod.instInv (n : ℕ) : Inv (ZMod n)

--| def ZMod.unitOfCoprime {n : ℕ} (x : ℕ) (h : x.Coprime n) : (ZMod n)ˣ
--|   `unitOfCoprime` makes an element of `(ZMod n)ˣ` given a natural number `x` and a proof that
--|   `x` is coprime to `n`
-- total

--| def ZMod.unitsEquivCoprime {n : ℕ} [NeZero n] : (ZMod n)ˣ ≃ { x // x.val.Coprime n }
--|   Equivalence between the units of `ZMod n` and the subtype of terms `x : ZMod n` for which
--|   `x.val` is coprime to `n`
-- total

--| def ZMod.chineseRemainder {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) ≃+* ZMod m × ZMod n
--|   The **Chinese remainder theorem**. For a pair of coprime natural numbers, `m` and `n`, the
--|   rings `ZMod (m * n)` and `ZMod m × ZMod n` are isomorphic.
--|
--|   See `Ideal.quotientInfRingEquivPiQuotient` for the Chinese remainder theorem for ideals in any
--|   ring.
-- total

--| instance ZMod.instUniqueUnitsOfNatNat : Unique (ZMod 2)ˣ

--| def ZMod.lift.{u_2} (n : ℕ) {A : Type u_2} [AddGroup A] :
--|    { f // f ↑n = 0 } ≃ (ZMod n →+ A)
--|   The map from `ZMod n` induced by `f : ℤ →+ A` that maps `n` to `0`.
-- total

--| instance AddSubgroupClass.instZModSMul.{u_1, u_2} {n : ℕ} {S : Type u_1} {G : Type u_2}
--|    [AddCommGroup G] [SetLike S G] [AddSubgroupClass S G] {K : S} [Module (ZMod n) G] :
--|    SMul (ZMod n) ↥K

--| instance AddSubgroupClass.instZModModule.{u_1, u_2} {n : ℕ} {S : Type u_1} {G : Type u_2}
--|    [AddCommGroup G] [SetLike S G] [AddSubgroupClass S G] {K : S} [Module (ZMod n) G] :
--|    Module (ZMod n) ↥K

--| def Nat.residueClassesEquiv (N : ℕ) [NeZero N] : ℕ ≃ ZMod N × ℕ
--|   Equivalence between `ℕ` and `ZMod N × ℕ`, sending `n` to `(n mod N, n / N)`.
-- total

/-! ## Tags of operations not declared in this module -/

-- `ZMod.inv`: `a * a⁻¹ = gcd a.val n`, so `a⁻¹` is a junk value unless `a` is a unit.
declare_well_defined (n : ℕ) (a : ZMod n) : a⁻¹ if [IsUnit a]
