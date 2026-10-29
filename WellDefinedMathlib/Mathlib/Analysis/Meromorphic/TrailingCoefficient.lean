module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import all Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Meromorphic.Order

/-!
# Well-definedness tags for `Mathlib.Analysis.Meromorphic.TrailingCoefficient`

Mirror of `Mathlib.Analysis.Meromorphic.TrailingCoefficient` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.Meromorphic.TrailingCoefficient`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def meromorphicTrailingCoeffAt.{u_1, u_2} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (x : 𝕜) : E
--|   If `f` is meromorphic of finite order at a point `x`, the trailing coefficient is defined as
--|   the (unique!) value `g x` for a presentation of `f` in the form `(z - x) ^ order • g z` with
--|   `g` analytic at `x`. In all other cases, the trailing coefficient is defined to be zero.
-- Questionable: the docstring documents `0` "in all other cases", i.e. for
-- non-meromorphic `f` (`meromorphicTrailingCoeffAt_of_not_MeromorphicAt`). The value `0` at
-- infinite order (`f` locally zero) is kept as the honest trailing coefficient of `0`.
-- trusted: defined by `Classical.choose` of a presentation, the obligation is a `∀ᶠ` over the
-- unfolded choice term
declare_well_defined trusted {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (x : 𝕜) :
  meromorphicTrailingCoeffAt f x if MeromorphicAt f x

/-! ## Tags of operations not declared in this module -/
