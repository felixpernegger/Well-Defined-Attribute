module

public import Mathlib.Data.ENat.Basic
import all Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Data.ENat.Basic`

Mirror of `Mathlib.Data.ENat.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.ENat.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance instPreorderENat : Preorder ℕ∞

--| instance instLinearOrderENat : LinearOrder ℕ∞

--| instance instOneENat : One ℕ∞

--| instance instOrderBotENat : OrderBot ℕ∞

--| instance instLEENat : LE ℕ∞

--| instance instOrderTopENat : OrderTop ℕ∞

--| instance instSubENat : Sub ℕ∞

--| instance instLTENat : LT ℕ∞

--| instance instAddENat : Add ℕ∞

--| instance instBotENat : Bot ℕ∞

--| instance instZeroENat : Zero ℕ∞

--| def ENat.lift (x : ℕ∞) (h : x < ⊤) : ℕ
--|   Convert a `ℕ∞` to a `ℕ` using a proof that it is not infinite.
-- total

--| instance ENat.instWellFoundedRelation : WellFoundedRelation ℕ∞

--| def ENat.toNat : ℕ∞ → ℕ
--|   Conversion of `ℕ∞` to `ℕ` sending `∞` to `0`.
-- Questionable: `toNat ⊤ = 0` is documented, but `⊤` is not a natural number.
declare_well_defined (x : ℕ∞) : x.toNat if x ≠ ⊤

--| def ENat.map.{u_1} {α : Type u_1} (f : ℕ → α) (k : ℕ∞) : WithTop α
--|   Specialization of `WithTop.map` to `ENat`.
-- total

--| def OneHom.ENatMap.{u_2} {N : Type u_2} [One N] (f : OneHom ℕ N) : OneHom ℕ∞ (WithTop N)
--|   A version of `ENat.map` for `OneHom`s.
-- total

--| def ZeroHom.ENatMap.{u_2} {N : Type u_2} [Zero N] (f : ZeroHom ℕ N) :
--|    ZeroHom ℕ∞ (WithTop N)
--|   A version of `ENat.map` for `ZeroHom`s.
-- total

--| def AddHom.ENatMap.{u_2} {N : Type u_2} [Add N] (f : ℕ →ₙ+ N) : ℕ∞ →ₙ+ WithTop N
--|   A version of `WithTop.map` for `AddHom`s.
-- total

/-! ## Tags of operations not declared in this module -/

-- Truncated subtraction, also `⊤ - ⊤ = 0`.
declare_well_defined (a b : ℕ∞) : a - b if [b ≤ a, b ≠ ⊤]
