module

public import Mathlib.Analysis.RCLike.Inner
import all Mathlib.Analysis.RCLike.Inner
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Well-definedness tags for `Mathlib.Analysis.RCLike.Inner`

Mirror of `Mathlib.Analysis.RCLike.Inner` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.RCLike.Inner`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def RCLike.wInner.{u_1, u_3, u_4} {ι : Type u_1} {𝕜 : Type u_3} {E : ι → Type u_4}
--|    [Fintype ι] [RCLike 𝕜] [(i : ι) → SeminormedAddCommGroup (E i)]
--|    [(i : ι) → InnerProductSpace 𝕜 (E i)] (w : ι → ℝ) (f g : (i : ι) → E i) : 𝕜
--|   Weighted inner product giving rise to the L2 norm, denoted as `⟪g, f⟫_[𝕜, w]`.
-- A finite weighted sum; `0` over an empty index type is the honest empty sum.
-- total

--| abbrev RCLike.cWeight.{u_1} {ι : Type u_1} [Fintype ι] : ι → ℝ
--|   The weight function making `wInner` into the compact inner product.
-- The constant `(card ι)⁻¹`; for empty `ι` the function has no values.
-- total

/-! ## Tags of operations not declared in this module -/
