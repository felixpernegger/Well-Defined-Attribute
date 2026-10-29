module

public import Mathlib.Data.DFinsupp.Defs
import all Mathlib.Data.DFinsupp.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `Mathlib.Data.DFinsupp.Defs`

Mirror of `Mathlib.Data.DFinsupp.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.DFinsupp.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance DFinsupp.instDFunLike.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)] :
--|    DFunLike (Π₀ (i : ι), β i) ι β

--| instance DFinsupp.instZero.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)] :
--|    Zero (Π₀ (i : ι), β i)

--| def DFinsupp.mapRange.{u, v₁, v₂} {ι : Type u} {β₁ : ι → Type v₁} {β₂ : ι → Type v₂}
--|    [(i : ι) → Zero (β₁ i)] [(i : ι) → Zero (β₂ i)] (f : (i : ι) → β₁ i → β₂ i)
--|    (hf : ∀ (i : ι), f i 0 = 0) (x : Π₀ (i : ι), β₁ i) : Π₀ (i : ι), β₂ i
--|   The composition of `f : β₁ → β₂` and `g : Π₀ i, β₁ i` is `mapRange f hf g : Π₀ i, β₂ i`, well
--|   defined when `f 0 = 0`.
--|
--|   This preserves the structure on `f`, and exists in various bundled forms for when `f` is
--|   itself bundled:
--|
--|   * `DFinsupp.mapRange.addMonoidHom`
--|   …
-- total

--| def DFinsupp.zipWith.{u, v, v₁, v₂} {ι : Type u} {β : ι → Type v} {β₁ : ι → Type v₁}
--|    {β₂ : ι → Type v₂} [(i : ι) → Zero (β i)] [(i : ι) → Zero (β₁ i)]
--|    [(i : ι) → Zero (β₂ i)] (f : (i : ι) → β₁ i → β₂ i → β i)
--|    (hf : ∀ (i : ι), f i 0 0 = 0) (x : Π₀ (i : ι), β₁ i) (y : Π₀ (i : ι), β₂ i) :
--|    Π₀ (i : ι), β i
--|   Let `f i` be a binary operation `β₁ i → β₂ i → β i` such that `f i 0 0 = 0`. Then `zipWith f
--|   hf` is a binary operation `Π₀ i, β₁ i → Π₀ i, β₂ i → Π₀ i, β i`.
-- total

--| def DFinsupp.piecewise.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    (x y : Π₀ (i : ι), β i) (s : Set ι) [(i : ι) → Decidable (i ∈ s)] : Π₀ (i : ι), β i
--|   `x.piecewise y s` is the finitely supported function equal to `x` on the set `s`, and to `y`
--|   on its complement.
-- total

--| instance DFinsupp.instAdd.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → AddZeroClass (β i)] :
--|    Add (Π₀ (i : ι), β i)

--| instance DFinsupp.addZeroClass.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddZeroClass (β i)] : AddZeroClass (Π₀ (i : ι), β i)

--| instance DFinsupp.hasNatScalar.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddMonoid (β i)] : SMul ℕ (Π₀ (i : ι), β i)

--| instance DFinsupp.instAddMonoid.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddMonoid (β i)] : AddMonoid (Π₀ (i : ι), β i)

--| def DFinsupp.coeFnAddMonoidHom.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddZeroClass (β i)] : (Π₀ (i : ι), β i) →+ (i : ι) → β i
--|   Coercion from a `DFinsupp` to a pi type is an `AddMonoidHom`.
-- total

--| instance DFinsupp.addCommMonoid.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddCommMonoid (β i)] : AddCommMonoid (Π₀ (i : ι), β i)

--| instance DFinsupp.instNeg.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → AddGroup (β i)] :
--|    Neg (Π₀ (i : ι), β i)

--| instance DFinsupp.instSub.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → AddGroup (β i)] :
--|    Sub (Π₀ (i : ι), β i)

--| instance DFinsupp.hasIntScalar.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddGroup (β i)] : SMul ℤ (Π₀ (i : ι), β i)

--| instance DFinsupp.instAddGroup.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddGroup (β i)] : AddGroup (Π₀ (i : ι), β i)

--| instance DFinsupp.addCommGroup.{u, v} {ι : Type u} {β : ι → Type v}
--|    [(i : ι) → AddCommGroup (β i)] : AddCommGroup (Π₀ (i : ι), β i)

--| def DFinsupp.filter.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    (p : ι → Prop) [DecidablePred p] (x : Π₀ (i : ι), β i) : Π₀ (i : ι), β i
--|   `Filter p f` is the function which is `f i` if `p i` is true and 0 otherwise.
-- total

--| def DFinsupp.filterAddMonoidHom.{u, v} {ι : Type u} (β : ι → Type v)
--|    [(i : ι) → AddZeroClass (β i)] (p : ι → Prop) [DecidablePred p] :
--|    (Π₀ (i : ι), β i) →+ Π₀ (i : ι), β i
--|   `DFinsupp.filter` as an `AddMonoidHom`.
-- total

--| def DFinsupp.subtypeDomain.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    (p : ι → Prop) [DecidablePred p] (x : Π₀ (i : ι), β i) : Π₀ (i : Subtype p), β ↑i
--|   `subtypeDomain p f` is the restriction of the finitely supported function `f` to the subtype
--|   `p`.
-- total

--| def DFinsupp.subtypeDomainAddMonoidHom.{u, v} {ι : Type u} (β : ι → Type v)
--|    [(i : ι) → AddZeroClass (β i)] (p : ι → Prop) [DecidablePred p] :
--|    (Π₀ (i : ι), β i) →+ Π₀ (i : Subtype p), β ↑i
--|   `subtypeDomain` but as an `AddMonoidHom`.
-- total

--| def DFinsupp.mk.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    [DecidableEq ι] (s : Finset ι) (x : (i : ↑↑s) → β ↑i) : Π₀ (i : ι), β i
--|   Create an element of `Π₀ i, β i` from a finset `s` and a function `x` defined on this
--|   `Finset`.
-- total

--| instance DFinsupp.unique.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    [∀ (i : ι), Subsingleton (β i)] : Unique (Π₀ (i : ι), β i)

--| instance DFinsupp.uniqueOfIsEmpty.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    [IsEmpty ι] : Unique (Π₀ (i : ι), β i)

--| def DFinsupp.equivFunOnFintype.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    [Fintype ι] : (Π₀ (i : ι), β i) ≃ ((i : ι) → β i)
--|   Given `Fintype ι`, `equivFunOnFintype` is the `Equiv` between `Π₀ i, β i` and `Π i, β i`. (All
--|   dependent functions on a finite type are finitely supported.)
-- total

--| def DFinsupp.single.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    [DecidableEq ι] (i : ι) (b : β i) : Π₀ (i : ι), β i
--|   The function `single i b : Π₀ i, β i` sends `i` to `b` and all other points to `0`.
-- total

--| def DFinsupp.erase.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    [DecidableEq ι] (i : ι) (x : Π₀ (i : ι), β i) : Π₀ (i : ι), β i
--|   Redefine `f i` to be `0`.
-- total

--| def DFinsupp.update.{u, v} {ι : Type u} {β : ι → Type v} [(i : ι) → Zero (β i)]
--|    [DecidableEq ι] (f : Π₀ (i : ι), β i) (i : ι) (b : β i) : Π₀ (i : ι), β i
--|   Replace the value of a `Π₀ i, β i` at a given point `i : ι` by a given value `b : β i`. If `b
--|   = 0`, this amounts to removing `i` from the support. Otherwise, `i` is added to it.
--|
--|   This is the (dependent) finitely-supported version of `Function.update`.
-- total

--| def DFinsupp.singleAddHom.{u, v} {ι : Type u} (β : ι → Type v) [DecidableEq ι]
--|    [(i : ι) → AddZeroClass (β i)] (i : ι) : β i →+ Π₀ (i : ι), β i
--|   `DFinsupp.single` as an `AddMonoidHom`.
-- total

--| def DFinsupp.eraseAddHom.{u, v} {ι : Type u} (β : ι → Type v) [DecidableEq ι]
--|    [(i : ι) → AddZeroClass (β i)] (i : ι) : (Π₀ (i : ι), β i) →+ Π₀ (i : ι), β i
--|   `DFinsupp.erase` as an `AddMonoidHom`.
-- total

--| def DFinsupp.mkAddGroupHom.{u, v} {ι : Type u} {β : ι → Type v} [DecidableEq ι]
--|    [(i : ι) → AddGroup (β i)] (s : Finset ι) : ((i : ↑↑s) → β ↑i) →+ Π₀ (i : ι), β i
--|   If `s` is a subset of `ι` then `mk_addGroupHom s` is the canonical additive group homomorphism
--|   from $\prod_{i\in s}\beta_i$ to $\prod_{\mathtt{i : \iota}}\beta_i$.
-- total

--| def DFinsupp.support.{u, v} {ι : Type u} {β : ι → Type v} [DecidableEq ι]
--|    [(i : ι) → Zero (β i)] [(i : ι) → (x : β i) → Decidable (x ≠ 0)]
--|    (f : Π₀ (i : ι), β i) : Finset ι
--|   Set `{i | f x ≠ 0}` as a `Finset`.
-- total

--| def DFinsupp.subtypeSupportEqEquiv.{u, v} {ι : Type u} {β : ι → Type v} [DecidableEq ι]
--|    [(i : ι) → Zero (β i)] [(i : ι) → (x : β i) → Decidable (x ≠ 0)] (s : Finset ι) :
--|    { f // f.support = s } ≃ ((i : ↥s) → { x // x ≠ 0 })
--|   Equivalence between dependent functions with finite support `s : Finset ι` and functions `∀ i,
--|   {x : β i // x ≠ 0}`.
-- total

--| def DFinsupp.sigmaFinsetFunEquiv.{u, v} {ι : Type u} {β : ι → Type v} [DecidableEq ι]
--|    [(i : ι) → Zero (β i)] [(i : ι) → (x : β i) → Decidable (x ≠ 0)] :
--|    (Π₀ (i : ι), β i) ≃ (s : Finset ι) × ((i : ↥s) → { x // x ≠ 0 })
--|   Equivalence between all dependent finitely supported functions `f : Π₀ i, β i` and type of
--|   pairs `⟨s : Finset ι, f : ∀ i : s, {x : β i // x ≠ 0}⟩`.
-- total

--| def DFinsupp.comapDomain.{u, v, u_1} {ι : Type u} {β : ι → Type v} {κ : Type u_1}
--|    [(i : ι) → Zero (β i)] (h : κ → ι) (hh : Function.Injective h)
--|    (f : Π₀ (i : ι), β i) : Π₀ (k : κ), β (h k)
--|   Reindexing (and possibly removing) terms of a dfinsupp.
-- total

--| def DFinsupp.comapDomain'.{u, v, u_1} {ι : Type u} {β : ι → Type v} {κ : Type u_1}
--|    [(i : ι) → Zero (β i)] (h : κ → ι) {h' : ι → κ} (hh' : Function.LeftInverse h' h)
--|    (f : Π₀ (i : ι), β i) : Π₀ (k : κ), β (h k)
--|   A computable version of `comapDomain` when an explicit left inverse is provided.
-- total

--| def DFinsupp.equivCongrLeft.{u, v, u_1} {ι : Type u} {β : ι → Type v} {κ : Type u_1}
--|    [(i : ι) → Zero (β i)] (h : ι ≃ κ) : (Π₀ (i : ι), β i) ≃ Π₀ (k : κ), β (h.symm k)
--|   Reindexing terms of a dfinsupp.
--|
--|   This is the dfinsupp version of `Equiv.piCongrLeft'`.
-- total

--| def DFinsupp.extendWith.{u, v} {ι : Type u} {α : Option ι → Type v}
--|    [(i : Option ι) → Zero (α i)] (a : α none) (f : Π₀ (i : ι), α (some i)) :
--|    Π₀ (i : Option ι), α i
--|   Adds a term to a dfinsupp, making a dfinsupp indexed by an `Option`.
--|
--|   This is the dfinsupp version of `Option.rec`.
-- total

--| def DFinsupp.equivProdDFinsupp.{u, v} {ι : Type u} {α : Option ι → Type v}
--|    [(i : Option ι) → Zero (α i)] :
--|    (Π₀ (i : Option ι), α i) ≃ α none × Π₀ (i : ι), α (some i)
--|   Bijection obtained by separating the term of index `none` of a dfinsupp over `Option ι`.
--|
--|   This is the dfinsupp version of `Equiv.piOptionEquivProd`.
-- total

--| def DFinsupp.mapRange.addMonoidHom.{u, v₁, v₂} {ι : Type u} {β₁ : ι → Type v₁}
--|    {β₂ : ι → Type v₂} [(i : ι) → AddZeroClass (β₁ i)] [(i : ι) → AddZeroClass (β₂ i)]
--|    (f : (i : ι) → β₁ i →+ β₂ i) : (Π₀ (i : ι), β₁ i) →+ Π₀ (i : ι), β₂ i
--|   `DFinsupp.mapRange` as an `AddMonoidHom`.
-- total

--| def DFinsupp.mapRange.addEquiv.{u, v₁, v₂} {ι : Type u} {β₁ : ι → Type v₁}
--|    {β₂ : ι → Type v₂} [(i : ι) → AddZeroClass (β₁ i)] [(i : ι) → AddZeroClass (β₂ i)]
--|    (e : (i : ι) → β₁ i ≃+ β₂ i) : (Π₀ (i : ι), β₁ i) ≃+ Π₀ (i : ι), β₂ i
--|   `DFinsupp.mapRange.addMonoidHom` as an `AddEquiv`.
-- total

/-! ## Tags of operations not declared in this module -/
