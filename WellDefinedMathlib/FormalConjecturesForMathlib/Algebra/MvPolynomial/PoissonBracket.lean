module

public import FormalConjecturesForMathlib.Algebra.MvPolynomial.PoissonBracket
import all FormalConjecturesForMathlib.Algebra.MvPolynomial.PoissonBracket
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Algebra.MvPolynomial.PoissonBracket`

Mirror of `FormalConjecturesForMathlib.Algebra.MvPolynomial.PoissonBracket` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Algebra.MvPolynomial.PoissonBracket`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MvPolynomial.poissonBracket.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [CommRing R]
--|    [Fintype σ] (f g : MvPolynomial (σ ⊕ σ) R) : MvPolynomial (σ ⊕ σ) R
--|   The canonical Poisson bracket on `MvPolynomial (σ ⊕ σ) R`, given by $\{f, g\} = \sum_{i}
--|   (\partial_{x_i} f \cdot \partial_{y_i} g
--|   - \partial_{y_i} f \cdot \partial_{x_i} g)$ where $x_i$ (resp. $y_i$) is the variable indexed
--|   by `Sum.inl i` (resp. `Sum.inr i`).
-- total

/-! ## Tags of operations not declared in this module -/
