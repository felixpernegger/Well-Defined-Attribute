module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import all Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`

Mirror of `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev ordinaryHypergeometricCoefficient.{u_1} {𝕂 : Type u_1} [Field 𝕂] (a b c : 𝕂) (n : ℕ) :
--|    𝕂
--|   The coefficients in the ordinary hypergeometric sum.
-- `(n !)⁻¹` and `((c)ₙ)⁻¹` are junk when they vanish (`c ∈ {0, -1, …, -(n - 1)}`).
declare_well_defined {𝕂 : Type*} [Field 𝕂] (a b c : 𝕂) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c n if [CharZero 𝕂, ∀ k < n, c ≠ -(k : 𝕂)] by
  · exact_mod_cast Nat.factorial_ne_zero n
  · rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, h⟩
    exact h_wd_2 k hk (by rw [h, neg_neg])

--| def ordinaryHypergeometricSeries.{u_1, u_2} {𝕂 : Type u_1} (𝔸 : Type u_2) [Field 𝕂]
--|    [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) :
--|    FormalMultilinearSeries 𝕂 𝔸 𝔸
--|   `ordinaryHypergeometricSeries 𝔸 (a b c : 𝕂)` is a `FormalMultilinearSeries`. Its sum is the
--|   `ordinaryHypergeometric` map.
-- As `ordinaryHypergeometricCoefficient`, for every `n` (the pole condition of
-- `ordinaryHypergeometric`).
declare_well_defined {𝕂 : Type*} (𝔸 : Type*) [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) :
    ordinaryHypergeometricSeries 𝔸 a b c if [CharZero 𝕂, ∀ n : ℕ, c ≠ -(n : 𝕂)]

--| def ordinaryHypergeometric.{u_1, u_2} {𝕂 : Type u_1} {𝔸 : Type u_2} [Field 𝕂] [Ring 𝔸]
--|    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) (x : 𝔸) : 𝔸
--|   `ordinaryHypergeometric (a b c : 𝕂) : 𝔸 → 𝔸`, denoted `₂F₁`, is the ordinary hypergeometric
--|   map, defined as the sum of the `FormalMultilinearSeries` `ordinaryHypergeometricSeries 𝔸 a b
--|   c`.
--|
--|   Note that this takes the junk value `0` outside the radius of convergence and for the poles.
-- "Inside the radius of convergence" is read as summability of the series (it is summed with
-- `tsum`, in a general topological algebra); the pole condition excludes every `c ∈ -ℕ`, even
-- when `a` or `b` terminates the series earlier.
-- `CharZero 𝕂`, as for the coefficients: the series divides by `n!`.
declare_well_defined {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (a b c : 𝕂) (x : 𝔸) :
    ordinaryHypergeometric a b c x if
      [CharZero 𝕂, ∀ n : ℕ, c ≠ -(n : 𝕂),
       Summable fun n : ℕ => ordinaryHypergeometricSeries 𝔸 a b c n (fun _ => x)] by
  · exact Filter.Eventually.of_forall fun _ => ⟨h_wd_1, h_wd_2⟩

/-! ## Tags of operations not declared in this module -/
