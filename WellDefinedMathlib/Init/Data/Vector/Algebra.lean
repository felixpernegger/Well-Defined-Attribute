module

public import Init.Data.Vector.Algebra
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Lex.Basic
public import WellDefinedMathlib.Init.Data.Fin.Iterate
public import WellDefinedMathlib.Init.Data.Fin.Log2
public import WellDefinedMathlib.Init.Data.Order.Ord
public import WellDefinedMathlib.Init.Data.String.Basic
public import WellDefinedMathlib.Init.Data.Vector.Basic

/-!
# Well-definedness tags for `Init.Data.Vector.Algebra`

Mirror of `Init.Data.Vector.Algebra` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Vector.Algebra`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Vector.zero.{u_1} {α : Type u_1} {n : Nat} [Zero α] : Vector α n
--|   The zero vector.
-- total

--| instance Vector.instZero.{u_1} {α : Type u_1} {n : Nat} [Zero α] : Zero (Vector α n)

--| def Vector.add.{u_1} {α : Type u_1} {n : Nat} [Add α] (xs ys : Vector α n) : Vector α n
--|   Componentwise addition of vectors.
-- total

--| instance Vector.instAdd.{u_1} {α : Type u_1} {n : Nat} [Add α] : Add (Vector α n)

--| def Vector.neg.{u_1} {α : Type u_1} {n : Nat} [Neg α] (xs : Vector α n) : Vector α n
--|   Componentwise negation of vectors.
-- total

--| instance Vector.instNeg.{u_1} {α : Type u_1} {n : Nat} [Neg α] : Neg (Vector α n)

--| def Vector.sub.{u_1} {α : Type u_1} {n : Nat} [Sub α] (xs ys : Vector α n) : Vector α n
--|   Componentwise subtraction of vectors.
-- total

--| instance Vector.instSub.{u_1} {α : Type u_1} {n : Nat} [Sub α] : Sub (Vector α n)

--| def Vector.mul.{u_1} {α : Type u_1} {n : Nat} [Mul α] (xs ys : Vector α n) : Vector α n
--|   Componentwise multiplication of vectors.
-- total

--| def Vector.instMul.{u_1} {α : Type u_1} {n : Nat} [Mul α] : Mul (Vector α n)
--|   Pointwise multiplication of vectors. This is not a global instance as in some applications
--|   different multiplications may be relevant.
-- total

--| def Vector.hmul.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} {n : Nat}
--|    [HMul α β γ] (c : α) (xs : Vector β n) : Vector γ n
--|   Heterogeneous componentwise scalar multiplication of vectors.
-- total

--| instance Vector.instHMul.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} {n : Nat}
--|    [HMul α β γ] : HMul α (Vector β n) (Vector γ n)

--| def Vector.smul.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} [SMul α β] (c : α)
--|    (xs : Vector β n) : Vector β n
--|   Componentwise scalar multiplication of vectors.
-- total

--| instance Vector.instSMul.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} [SMul α β] :
--|    SMul α (Vector β n)

/-! ## Tags of operations not declared in this module -/
