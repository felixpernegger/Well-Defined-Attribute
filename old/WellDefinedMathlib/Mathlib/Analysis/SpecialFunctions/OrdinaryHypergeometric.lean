import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.NumberTheory.Divisors
import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`

Mirror of `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric` (see `old/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev ordinaryHypergeometricCoefficient.{u_1} {𝕂 : Type u_1} [Field 𝕂] (a b c : 𝕂) (n : ℕ) :
--|    𝕂
--|   The coefficients in the ordinary hypergeometric sum.

--| def ordinaryHypergeometricSeries.{u_1, u_2} {𝕂 : Type u_1} (𝔸 : Type u_2) [Field 𝕂]
--|    [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) :
--|    FormalMultilinearSeries 𝕂 𝔸 𝔸
--|   `ordinaryHypergeometricSeries 𝔸 (a b c : 𝕂)` is a `FormalMultilinearSeries`. Its sum is the
--|   `ordinaryHypergeometric` map.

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
declare_well_defined {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (a b c : 𝕂) (x : 𝔸) :
    ordinaryHypergeometric a b c x if
      [∀ n : ℕ, c ≠ -(n : 𝕂),
       Summable fun n : ℕ => ordinaryHypergeometricSeries 𝔸 a b c n (fun _ => x)]

/-! ## Tags of operations not declared in this module -/
