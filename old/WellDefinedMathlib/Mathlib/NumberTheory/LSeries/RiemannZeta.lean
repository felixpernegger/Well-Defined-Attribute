import Mathlib.NumberTheory.LSeries.RiemannZeta
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorBundle.Tangent
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LSeries.RiemannZeta`

Mirror of `Mathlib.NumberTheory.LSeries.RiemannZeta` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.LSeries.RiemannZeta`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def completedRiemannZeta₀ (s : ℂ) : ℂ
--|   The completed Riemann zeta function with its poles removed, `Λ(s) + 1 / s - 1 / (s - 1)`.

--| def completedRiemannZeta (s : ℂ) : ℂ
--|   The completed Riemann zeta function, `Λ(s)`, which satisfies `Λ(s) = π ^ (-s / 2) Γ(s / 2)
--|   ζ(s)` (up to a minor correction at `s = 0`).

--| def riemannZeta (a : ℂ) : ℂ
--|   The Riemann zeta function `ζ(s)`.
declare_well_defined (s : ℂ) : riemannZeta s if s ≠ 1

--| def RiemannHypothesis : Prop
--|   A formal statement of the **Riemann hypothesis** – constructing a term of this type is worth a
--|   million dollars.

/-! ## Tags of operations not declared in this module -/
