module

public import Mathlib.Basic.Real.ENatENNReal
import all Mathlib.Basic.Real.ENatENNReal
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic

/-!
# Well-definedness tags for `Mathlib.Basic.Real.ENatENNReal`

Mirror of `Mathlib.Basic.Real.ENatENNReal` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Basic.Real.ENatENNReal`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ENat.toENNReal : ℕ∞ → ENNReal
--|   Coercion from `ℕ∞` to `ℝ≥0∞`.
-- total

--| instance ENat.hasCoeENNReal : CoeTC ℕ∞ ENNReal

--| def ENat.toENNRealOrderEmbedding : ℕ∞ ↪o ENNReal
--|   Coercion `ℕ∞ → ℝ≥0∞` as an `OrderEmbedding`.
-- total

--| def ENat.toENNRealRingHom : ℕ∞ →+* ENNReal
--|   Coercion `ℕ∞ → ℝ≥0∞` as a ring homomorphism.
-- total

/-! ## Tags of operations not declared in this module -/
