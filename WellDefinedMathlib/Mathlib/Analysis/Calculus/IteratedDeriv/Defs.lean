module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import all Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.IteratedDeriv.Defs`

Mirror of `Mathlib.Analysis.Calculus.IteratedDeriv.Defs` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.Calculus.IteratedDeriv.Defs`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def iteratedDeriv.{u_1, u_2} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2}
--|    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ) (f : 𝕜 → F) (x : 𝕜) : F
--|   The `n`-th iterated derivative of a function from `𝕜` to `F`, as a function from `𝕜` to `F`.
-- Questionable: undocumented junk: this is `deriv^[n] f x`, junk when some lower
-- derivative is not differentiable near `x`. `ContDiffAt 𝕜 n f x` is sufficient, not necessary.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (n : ℕ) (f : 𝕜 → F) (x : 𝕜) :
  iteratedDeriv n f x if ContDiffAt 𝕜 n f x

--| def iteratedDerivWithin.{u_1, u_2} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ) (f : 𝕜 → F)
--|    (s : Set 𝕜) (x : 𝕜) : F
--|   The `n`-th iterated derivative of a function from `𝕜` to `F` within a set `s`, as a function
--|   from `𝕜` to `F`.
-- Questionable: as `iteratedDeriv`; the module docstring adds that it "only behaves
-- well when `s` has the unique derivative property" (`iteratedDerivWithin_eq_iteratedDeriv`).
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (n : ℕ) (f : 𝕜 → F) (s : Set 𝕜) (x : 𝕜) :
  iteratedDerivWithin n f s x if [ContDiffWithinAt 𝕜 n f s x, UniqueDiffOn 𝕜 s, x ∈ s]

/-! ## Tags of operations not declared in this module -/
