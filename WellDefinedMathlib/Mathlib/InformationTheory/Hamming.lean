module

public import Mathlib.InformationTheory.Hamming
import all Mathlib.InformationTheory.Hamming
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.EReal.Basic
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.InformationTheory.Hamming`

Mirror of `Mathlib.InformationTheory.Hamming` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.InformationTheory.Hamming`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def hammingDist.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [Fintype ι]
--|    [(i : ι) → DecidableEq (β i)] (x y : (i : ι) → β i) : ℕ
--|   The Hamming distance function to the naturals.
-- total

--| def hammingNorm.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [Fintype ι]
--|    [(i : ι) → DecidableEq (β i)] [(i : ι) → Zero (β i)] (x : (i : ι) → β i) : ℕ
--|   The Hamming weight function to the naturals.
-- total

--| def Hamming.{u_1, u_2} {ι : Type u_1} (β : ι → Type u_2) : Type (max u_1 u_2)
--|   Type synonym for a Pi type which inherits the usual algebraic instances, but is equipped with
--|   the Hamming metric and norm, instead of `Pi.normedAddCommGroup` which uses the sup norm.
-- total

--| instance Hamming.instFintypeOfDecidableEq.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3}
--|    [DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (β i)] : Fintype (Hamming β)

--| instance Hamming.instZero.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [(i : ι) → Zero (β i)] :
--|    Zero (Hamming β)

--| instance Hamming.instNeg.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [(i : ι) → Neg (β i)] :
--|    Neg (Hamming β)

--| instance Hamming.instAdd.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [(i : ι) → Add (β i)] :
--|    Add (Hamming β)

--| instance Hamming.instSub.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [(i : ι) → Sub (β i)] :
--|    Sub (Hamming β)

--| instance Hamming.instSMul.{u_1, u_2, u_3} {α : Type u_1} {ι : Type u_2} {β : ι → Type u_3}
--|    [(i : ι) → SMul α (β i)] : SMul α (Hamming β)

--| instance Hamming.instSMulWithZero.{u_1, u_2, u_3} {α : Type u_1} {ι : Type u_2}
--|    {β : ι → Type u_3} [Zero α] [(i : ι) → Zero (β i)]
--|    [(i : ι) → SMulWithZero α (β i)] : SMulWithZero α (Hamming β)

--| instance Hamming.instAddMonoid.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3}
--|    [(i : ι) → AddMonoid (β i)] : AddMonoid (Hamming β)

--| instance Hamming.instAddGroup.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3}
--|    [(i : ι) → AddGroup (β i)] : AddGroup (Hamming β)

--| instance Hamming.instAddCommMonoid.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3}
--|    [(i : ι) → AddCommMonoid (β i)] : AddCommMonoid (Hamming β)

--| instance Hamming.instAddCommGroup.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3}
--|    [(i : ι) → AddCommGroup (β i)] : AddCommGroup (Hamming β)

--| instance Hamming.instModule.{u_2, u_4, u_5} {ι : Type u_2} (α : Type u_5) [Semiring α]
--|    (β : ι → Type u_4) [(i : ι) → AddCommMonoid (β i)] [(i : ι) → Module α (β i)] :
--|    Module α (Hamming β)

--| def Hamming.toHamming.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} :
--|    ((i : ι) → β i) ≃ Hamming β
--|   `Hamming.toHamming` is the identity function to the `Hamming` of a type.
-- total

--| def Hamming.ofHamming.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} :
--|    Hamming β ≃ ((i : ι) → β i)
--|   `Hamming.ofHamming` is the identity function from the `Hamming` of a type.
-- total

--| instance Hamming.instDist.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [Fintype ι]
--|    [(i : ι) → DecidableEq (β i)] : Dist (Hamming β)

--| instance Hamming.instPseudoMetricSpace.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [Fintype ι]
--|    [(i : ι) → DecidableEq (β i)] : PseudoMetricSpace (Hamming β)

--| instance Hamming.instMetricSpace.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [Fintype ι]
--|    [(i : ι) → DecidableEq (β i)] : MetricSpace (Hamming β)

--| instance Hamming.instNormOfZero.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3} [Fintype ι]
--|    [(i : ι) → DecidableEq (β i)] [(i : ι) → Zero (β i)] : Norm (Hamming β)

--| instance Hamming.instNormedAddGroupOfAddGroup.{u_2, u_3} {ι : Type u_2} {β : ι → Type u_3}
--|    [Fintype ι] [(i : ι) → DecidableEq (β i)] [(i : ι) → AddGroup (β i)] :
--|    NormedAddGroup (Hamming β)

--| instance Hamming.instNormedAddCommGroupOfAddCommGroup.{u_2, u_3} {ι : Type u_2}
--|    {β : ι → Type u_3} [Fintype ι] [(i : ι) → DecidableEq (β i)]
--|    [(i : ι) → AddCommGroup (β i)] : NormedAddCommGroup (Hamming β)

/-! ## Tags of operations not declared in this module -/
