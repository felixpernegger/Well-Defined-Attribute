module

public import Mathlib.Analysis.Meromorphic.Order
import all Mathlib.Analysis.Meromorphic.Order
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Analytic.Order
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Restrict

/-!
# Well-definedness tags for `Mathlib.Analysis.Meromorphic.Order`

Mirror of `Mathlib.Analysis.Meromorphic.Order` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Meromorphic.Order`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def meromorphicOrderAt.{u_1, u_2} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (x : 𝕜) :
--|    WithTop ℤ
--|   The order of a meromorphic function `f` at `z₀`, as an element of `ℤ ∪ {∞}`.
--|
--|   The order is defined to be `∞` if `f` is identically 0 on a neighbourhood of `z₀`, and
--|   otherwise the unique `n` such that `f` can locally be written as `f z = (z - z₀) ^ n • g z`,
--|   where `g` is analytic and does not vanish at `z₀`. See
--|   `MeromorphicAt.meromorphicOrderAt_eq_top_iff` and
--|   `MeromorphicAt.meromorphicOrderAt_eq_int_iff` for these equivalences.
--|   …
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (x : 𝕜) :
    meromorphicOrderAt f x if MeromorphicAt f x by
  · exact h.choose_spec

/-! ## Tags of operations not declared in this module -/
