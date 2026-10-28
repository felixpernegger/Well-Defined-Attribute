import Mathlib.NumberTheory.LSeries.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.Hull
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Affine.Isometry
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Determinant
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Continuum

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LSeries.Basic`

Mirror of `Mathlib.NumberTheory.LSeries.Basic` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.LSeries.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def LSeries.term (f : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ
--|   The `n`th term of the L-series of `f` evaluated at `s`. We set it to zero when `n = 0`.
-- `f n / n ^ s` for `n ≠ 0`; the documented `0` at `n = 0` is the absent term of a Dirichlet
-- series indexed from `1` (it makes `∑' n, term f s n` the L-series), not junk.
-- total

--| def LSeries (f : ℕ → ℂ) (s : ℂ) : ℂ
--|   The value of the L-series of the sequence `f` at the point `s` if it converges absolutely
--|   there, and `0` otherwise.
-- Questionable: the docstring documents "the sum of the infinite series if it exists and zero
-- otherwise" (`LSeries.eq_zero_of_not_LSeriesSummable`), the `tsum` junk; it is not the analytic
-- continuation.
declare_well_defined trusted (f : ℕ → ℂ) (s : ℂ) : LSeries f s if LSeriesSummable f s

--| def LSeriesSummable (f : ℕ → ℂ) (s : ℂ) : Prop
--|   `LSeriesSummable f s` indicates that the L-series of `f` converges absolutely at `s`.
-- total

--| def LSeriesHasSum (f : ℕ → ℂ) (s a : ℂ) : Prop
--|   This states that the L-series of the sequence `f` converges absolutely at `s` and that the
--|   value there is `a`.
-- total

--| def LSeries.delta (n : ℕ) : ℂ
--|   The indicator function of `{1} ⊆ ℕ` with values in `ℂ`.
-- total

/-! ## Tags of operations not declared in this module -/
