module

public import Mathlib.Data.EReal.Basic
import all Mathlib.Data.EReal.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic

/-!
# Well-definedness tags for `Mathlib.Data.EReal.Basic`

Mirror of `Mathlib.Data.EReal.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.EReal.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def EReal : Type
--|   The type of extended real numbers `[-∞, ∞]`, constructed as `WithBot (WithTop ℝ)`.
-- total

--| instance instOneEReal : One EReal

--| instance instZeroEReal : Zero EReal

--| instance instAddMonoidEReal : AddMonoid EReal

--| instance instAddCommMonoidWithOneEReal : AddCommMonoidWithOne EReal

--| instance instAddCommMonoidEReal : AddCommMonoid EReal

--| instance instPartialOrderEReal : PartialOrder EReal

--| instance instInfSetEReal : InfSet EReal

--| instance instBotEReal : Bot EReal

--| instance instSupSetEReal : SupSet EReal

--| instance instTopEReal : Top EReal

--| instance instLinearOrderEReal : LinearOrder EReal

--| instance instCompleteLinearOrderEReal : CompleteLinearOrder EReal

--| def Real.toEReal : ℝ → EReal
--|   The canonical inclusion from reals to ereals. Registered as a coercion.
-- total

--| instance EReal.instCoeReal : Coe ℝ EReal

--| def EReal.orderEmbedding : ℝ ↪o EReal
--|   The order embedding of `ℝ` into `EReal`.
-- total

--| def ENNReal.toEReal : ENNReal → EReal
--|   The canonical map from nonnegative extended reals to extended reals.
-- total

--| instance EReal.hasCoeENNReal : Coe ENNReal EReal

--| def EReal.rec.{u_1} {motive : EReal → Sort u_1} (bot : motive ⊥)
--|    (coe : (a : ℝ) → motive ↑a) (top : motive ⊤) (a : EReal) : motive a
--|   A recursor for `EReal` in terms of the coercion.
--|
--|   When working in term mode, note that pattern matching can be used directly, although this is
--|   prone to leaking the implementation details in terms of `Option`.
-- total

--| def EReal.mul : EReal → EReal → EReal
--|   The multiplication on `EReal`. Our definition satisfies `0 * x = x * 0 = 0` for any `x`, and
--|   picks the only sensible value elsewhere.
-- Questionable: `0 * ±∞ = 0` is documented (as in measure theory), but it is an
-- indeterminate form.
declare_well_defined (x y : EReal) : EReal.mul x y if
  [x = 0 → y ≠ ⊤ ∧ y ≠ ⊥, y = 0 → x ≠ ⊤ ∧ x ≠ ⊥]

--| instance EReal.instMul : Mul EReal

--| instance EReal.instMulZeroOneClass : MulZeroOneClass EReal

--| def EReal.toReal : EReal → ℝ
--|   The map from extended reals to reals sending infinities to zero.
-- Questionable: `±∞ ↦ 0` is documented, but `±∞` are not real numbers.
declare_well_defined (x : EReal) : x.toReal if [x ≠ ⊤, x ≠ ⊥]

--| def EReal.toENNReal (x : EReal) : ENNReal
--|   `x.toENNReal` returns `x` if it is nonnegative, `0` otherwise.
-- Questionable: `x.toENNReal = 0` for negative `x` is documented: a clamp.
declare_well_defined (x : EReal) : x.toENNReal if 0 ≤ x by
  · exact ne_bot_of_le_ne_bot (by simp) h_wd
  · exact EReal.toReal_nonneg h_wd

--| def EReal.neTopBotEquivReal : ↑{⊥, ⊤}ᶜ ≃ ℝ
--|   The set of numbers in `EReal` that are not equal to `±∞` is equivalent to `ℝ`.
-- total

/-! ## Tags of operations not declared in this module -/

-- Questionable: `⊤ + ⊥ = ⊥` is documented (as `⊥` absorbing), but it is an indeterminate form.
declare_well_defined (a b : EReal) : a + b if [a = ⊤ → b ≠ ⊥, a = ⊥ → b ≠ ⊤]

-- Overtagging fix: `EReal` is a complete lattice: `sSup`, `sInf`, `iSup` and `iInf` of all sets and families are
-- meaningful (`sSup ∅ = ⊥`), so the generic conditionally-complete tags do not apply.
declare_well_defined (s : Set EReal) : sSup s if []
declare_well_defined (s : Set EReal) : sInf s if []
declare_well_defined {ι : Sort*} (f : ι → EReal) : iSup f if []
declare_well_defined {ι : Sort*} (f : ι → EReal) : iInf f if []
