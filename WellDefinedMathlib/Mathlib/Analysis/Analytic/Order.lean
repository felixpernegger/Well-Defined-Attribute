module

public import Mathlib.Analysis.Analytic.Order
import all Mathlib.Analysis.Analytic.Order
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Well-definedness tags for `Mathlib.Analysis.Analytic.Order`

Mirror of `Mathlib.Analysis.Analytic.Order` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Analytic.Order`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def analyticOrderAt.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [NontriviallyNormedField 𝕜]
--|    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (z₀ : 𝕜) : ℕ∞
--|   The order of vanishing of `f` at `z₀`, as an element of `ℕ∞`.
--|
--|   The order is defined to be `∞` if `f` is identically 0 on a neighbourhood of `z₀`, and
--|   otherwise the unique `n` such that `f` can locally be written as `f z = (z - z₀) ^ n • g z`,
--|   where `g` is analytic and does not vanish at `z₀`. See `AnalyticAt.analyticOrderAt_eq_top` and
--|   `AnalyticAt.analyticOrderAt_eq_natCast` for these equivalences.
--|
--|   If `f` isn't analytic at `z₀`, then `analyticOrderAt f z₀` returns a junk value of `0`.
declare_well_defined {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (z₀ : 𝕜) :
    analyticOrderAt f z₀ if AnalyticAt 𝕜 f z₀

--| def analyticOrderNatAt.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2}
--|    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E)
--|    (z₀ : 𝕜) : ℕ
--|   The order of vanishing of `f` at `z₀`, as an element of `ℕ`.
--|
--|   The order is defined to be `0` if `f` is identically zero on a neighbourhood of `z₀`, and is
--|   otherwise the unique `n` such that `f` can locally be written as `f z = (z - z₀) ^ n • g z`,
--|   where `g` is analytic and does not vanish at `z₀`. See `AnalyticAt.analyticOrderAt_eq_top` and
--|   `AnalyticAt.analyticOrderAt_eq_natCast` for these equivalences.
--|
--|   If `f` isn't analytic at `z₀`, then `analyticOrderNatAt f z₀` returns a junk value of `0`.
-- The docstring presents `0` for locally-zero `f` as part of the definition, but the order of
-- vanishing of the zero function is `∞`, so we also treat that case as junk (restrictive choice).
declare_well_defined {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (z₀ : 𝕜) :
    analyticOrderNatAt f z₀ if [AnalyticAt 𝕜 f z₀, analyticOrderAt f z₀ ≠ ⊤]

/-! ## Tags of operations not declared in this module -/
