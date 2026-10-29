module

public import Mathlib.Data.Holor
import all Mathlib.Data.Holor
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Nat.Find

/-!
# Well-definedness tags for `Mathlib.Data.Holor`

Mirror of `Mathlib.Data.Holor` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Holor`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HolorIndex (ds : List ℕ) : Type
--|   `HolorIndex ds` is the type of valid index tuples used to identify an entry of a holor of
--|   dimensions `ds`.
-- total

--| def HolorIndex.take {ds₂ ds₁ : List ℕ} : HolorIndex (ds₁ ++ ds₂) → HolorIndex ds₁
--|   Take the first elements of a `HolorIndex`.
-- total

--| def HolorIndex.drop {ds₂ ds₁ : List ℕ} : HolorIndex (ds₁ ++ ds₂) → HolorIndex ds₂
--|   Drop the first elements of a `HolorIndex`.
-- total

--| def HolorIndex.assocRight {ds₁ ds₂ ds₃ : List ℕ} :
--|    HolorIndex (ds₁ ++ ds₂ ++ ds₃) → HolorIndex (ds₁ ++ (ds₂ ++ ds₃))
--|   Right associator for `HolorIndex`
-- total

--| def HolorIndex.assocLeft {ds₁ ds₂ ds₃ : List ℕ} :
--|    HolorIndex (ds₁ ++ (ds₂ ++ ds₃)) → HolorIndex (ds₁ ++ ds₂ ++ ds₃)
--|   Left associator for `HolorIndex`
-- total

--| def Holor.{u} (α : Type u) (ds : List ℕ) : Type u
--|   Holor (indexed collections of tensor coefficients)
-- total

--| instance Holor.instZero {α : Type} {ds : List ℕ} [Zero α] : Zero (Holor α ds)

--| instance Holor.instAdd {α : Type} {ds : List ℕ} [Add α] : Add (Holor α ds)

--| instance Holor.instNeg {α : Type} {ds : List ℕ} [Neg α] : Neg (Holor α ds)

--| instance Holor.instAddSemigroup {α : Type} {ds : List ℕ} [AddSemigroup α] :
--|    AddSemigroup (Holor α ds)

--| instance Holor.instAddCommSemigroup {α : Type} {ds : List ℕ} [AddCommSemigroup α] :
--|    AddCommSemigroup (Holor α ds)

--| instance Holor.instAddMonoid {α : Type} {ds : List ℕ} [AddMonoid α] : AddMonoid (Holor α ds)

--| instance Holor.instAddCommMonoid {α : Type} {ds : List ℕ} [AddCommMonoid α] :
--|    AddCommMonoid (Holor α ds)

--| instance Holor.instAddGroup {α : Type} {ds : List ℕ} [AddGroup α] : AddGroup (Holor α ds)

--| instance Holor.instAddCommGroup {α : Type} {ds : List ℕ} [AddCommGroup α] :
--|    AddCommGroup (Holor α ds)

--| instance Holor.instSMulOfMul {α : Type} {ds : List ℕ} [Mul α] : SMul α (Holor α ds)

--| instance Holor.instModule {α : Type} {ds : List ℕ} [Semiring α] : Module α (Holor α ds)

--| def Holor.mul {α : Type} {ds₁ ds₂ : List ℕ} [Mul α] (x : Holor α ds₁) (y : Holor α ds₂) :
--|    Holor α (ds₁ ++ ds₂)
--|   The tensor product of two holors.
-- total

--| def Holor.assocRight {α : Type} {ds₁ ds₂ ds₃ : List ℕ} :
--|    Holor α (ds₁ ++ ds₂ ++ ds₃) → Holor α (ds₁ ++ (ds₂ ++ ds₃))
--|   Right associator for `Holor`
-- total

--| def Holor.assocLeft {α : Type} {ds₁ ds₂ ds₃ : List ℕ} :
--|    Holor α (ds₁ ++ (ds₂ ++ ds₃)) → Holor α (ds₁ ++ ds₂ ++ ds₃)
--|   Left associator for `Holor`
-- total

--| def Holor.slice {α : Type} {d : ℕ} {ds : List ℕ} (x : Holor α (d :: ds)) (i : ℕ)
--|    (h : i < d) : Holor α ds
--|   A slice is a subholor consisting of all entries with initial index i.
-- total

--| def Holor.unitVec {α : Type} [Monoid α] [AddMonoid α] (d j : ℕ) : Holor α [d]
--|   The 1-dimensional "unit" holor with 1 in the `j`th position.
-- For `d ≤ j` there is no `j`-th position: the value is the zero holor.
declare_well_defined {α : Type} [Monoid α] [AddMonoid α] (d j : ℕ) :
  Holor.unitVec (α := α) d j if j < d

--| def Holor.cprank {α : Type} {ds : List ℕ} [Ring α] (x : Holor α ds) : ℕ
--|   The CP rank of a holor `x`: the smallest N such that `x` can be written as the sum of N holors
--|   of rank at most 1.
-- total

/-! ## Tags of operations not declared in this module -/
