module

public import Mathlib.Data.PNat.Basic
import all Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.Lex
public import WellDefinedMathlib.Mathlib.Order.SymmDiff
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Data.PNat.Basic`

Mirror of `Mathlib.Data.PNat.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.PNat.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance instDistribPNat : Distrib ℕ+

--| instance instAddCommSemigroupPNat : AddCommSemigroup ℕ+

--| instance instAddRightCancelSemigroupPNat : AddRightCancelSemigroup ℕ+

--| instance instMulPNat : Mul ℕ+

--| instance instAddPNat : Add ℕ+

--| instance instCommMonoidPNat : CommMonoid ℕ+

--| instance instAddLeftCancelSemigroupPNat : AddLeftCancelSemigroup ℕ+

--| instance PNat.instCancelCommMonoid : CancelCommMonoid ℕ+

--| def PNat.coeAddHom : ℕ+ →ₙ+ ℕ
--|   `coe` promoted to an `AddHom`, that is, a morphism which preserves addition.
-- total

--| def OrderIso.pnatIsoNat : ℕ+ ≃o ℕ
--|   The order isomorphism between ℕ and ℕ+ given by `succ`.
-- total

--| instance PNat.instOrderBot : OrderBot ℕ+

--| def PNat.caseStrongInductionOn.{u_1} {p : ℕ+ → Sort u_1} (a : ℕ+) (hz : p 1)
--|    (hi : (n : ℕ+) → ((m : ℕ+) → m ≤ n → p m) → p (n + 1)) : p a
--|   Strong induction on `ℕ+`, with `n = 1` treated separately.
-- total

--| def PNat.recOn.{u_1} (n : ℕ+) {p : ℕ+ → Sort u_1} (one : p 1)
--|    (succ : (n : ℕ+) → p n → p (n + 1)) : p n
--|   An induction principle for `ℕ+`: it takes values in `Sort*`, so it applies also to Types, not
--|   only to `Prop`.
-- total

--| def PNat.coeMonoidHom : ℕ+ →* ℕ
--|   `PNat.coe` promoted to a `MonoidHom`.
-- total

--| instance PNat.instSub : Sub ℕ+

/-! ## Tags of operations not declared in this module -/

-- Questionable: `a - b = 1` for `a ≤ b` is documented, but there is no positive difference.
declare_well_defined (a b : ℕ+) : a - b if b < a
