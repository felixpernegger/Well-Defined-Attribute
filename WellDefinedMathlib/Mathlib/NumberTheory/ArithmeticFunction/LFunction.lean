module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import all Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.NumberTheory.Divisors
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.PiTopology
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.NumberTheory.ArithmeticFunction.LFunction`

Mirror of `Mathlib.NumberTheory.ArithmeticFunction.LFunction` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.ArithmeticFunction.LFunction`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ArithmeticFunction.ofPowerSeries.{u_1} {R : Type u_1} [CommSemiring R] (q : ℕ) :
--|    PowerSeries R →ₐ[R] ArithmeticFunction R
--|   The arithmetic function corresponding to the Dirichlet series `f(q⁻ˢ)`. For example, if `f = 1
--|   + X + X² + ...` and `q = p`, then `f(q⁻ˢ) = 1 + p⁻ˢ + p⁻²ˢ + ...`.
--|
--|   If `q ≤ 1` then `k ↦ q ^ k` is not injective, so we use the junk value `f.constantCoeff`.
-- The definition is a bundled `AlgHom`, so the pattern is the hom itself (`R` cannot be inferred
-- from `q`).
declare_well_defined {R : Type*} [CommSemiring R] (q : ℕ) :
    ArithmeticFunction.ofPowerSeries (R := R) q if 1 < q by
  · intro a b hab
    simp [Nat.pow_right_injective h_wd hab]

--| def ArithmeticFunction.uniformSpace.{u_2} {R : Type u_2} [CommSemiring R] :
--|    UniformSpace (ArithmeticFunction R)
--|   A private uniform space instance on `ArithmeticFunction R` in order to define `eulerProduct`
--|   as a `tprod`. If `R` is viewed as having the discrete topology, then the resulting topology on
--|   `ArithmeticFunction R` is the topology of pointwise convergence (see `tendsto_iff`).
--|
--|   See `tendsTo_eulerProduct_of_tendsTo` for the outward facing `eulerProduct` API.
-- skip: local auxiliary instance for `eulerProduct`

--| def ArithmeticFunction.eulerProduct.{u_1, u_2} {ι : Type u_1} {R : Type u_2}
--|    [CommSemiring R] (f : ι → ArithmeticFunction R) : ArithmeticFunction R
--|   The Euler product of a family of arithmetic functions. Defined as a `tprod`, but see
--|   `tendsTo_eulerProduct_of_tendsTo` for the outward facing `eulerProduct` API.
-- Questionable: a `tprod` (junk `1` if not multipliable); the condition
-- is the hypothesis of `tendsTo_eulerProduct_of_tendsTo`, sufficient but not necessary.
declare_well_defined {ι R : Type*} [CommSemiring R] (f : ι → ArithmeticFunction R) (n : ℕ) :
  ArithmeticFunction.eulerProduct f n if
    ∀ m, ∀ᶠ i in Filter.cofinite, f i m = (1 : ArithmeticFunction R) m

/-! ## Tags of operations not declared in this module -/
