import Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.Data.Matrix.Mul
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.Ideal`

Mirror of `Mathlib.LinearAlgebra.Matrix.Ideal` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Matrix.Ideal`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Ideal.matrix.{u_1, u_2} {R : Type u_1} [Semiring R] (n : Type u_2) [Fintype n]
--|    [DecidableEq n] (I : Ideal R) : Ideal (Matrix n n R)
--|   The left ideal of matrices with entries in `I ≤ R`.
-- total

--| def RingCon.matrix.{u_1, u_2} {R : Type u_1} (n : Type u_2) [NonUnitalNonAssocSemiring R]
--|    [Fintype n] (c : RingCon R) : RingCon (Matrix n n R)
--|   The ring congruence of matrices with entries related by `c`.
-- total

--| def RingCon.ofMatrix.{u_1, u_2} {R : Type u_1} {n : Type u_2}
--|    [NonUnitalNonAssocSemiring R] [Fintype n] [DecidableEq n]
--|    (c : RingCon (Matrix n n R)) : RingCon R
--|   The congruence relation induced by `c` on `single i j`.
-- total

--| def TwoSidedIdeal.matrix.{u_1, u_2} {R : Type u_1} (n : Type u_2)
--|    [NonUnitalNonAssocRing R] [Fintype n] (I : TwoSidedIdeal R) :
--|    TwoSidedIdeal (Matrix n n R)
--|   The two-sided ideal of matrices with entries in `I ≤ R`.
-- total

--| def TwoSidedIdeal.equivMatrix.{u_1, u_2} {R : Type u_1} {n : Type u_2} [NonAssocRing R]
--|    [Fintype n] [Nonempty n] [DecidableEq n] :
--|    TwoSidedIdeal R ≃ TwoSidedIdeal (Matrix n n R)
--|   Two-sided ideals in $R$ correspond bijectively to those in $Mₙ(R)$. Given an ideal $I ≤ R$, we
--|   send it to $Mₙ(I)$. Given an ideal $J ≤ Mₙ(R)$, we send it to $\{Nᵢⱼ ∣ ∃ N ∈ J\}$.
-- total

--| def TwoSidedIdeal.orderIsoMatrix.{u_1, u_2} {R : Type u_1} {n : Type u_2} [NonAssocRing R]
--|    [Fintype n] [Nonempty n] [DecidableEq n] :
--|    TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R)
--|   Two-sided ideals in $R$ are order-isomorphic with those in $Mₙ(R)$. See also `equivMatrix`.
-- total

/-! ## Tags of operations not declared in this module -/
