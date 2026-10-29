module

public import Mathlib.Data.EReal.Operations
import all Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.EReal.Basic

/-!
# Well-definedness tags for `Mathlib.Data.EReal.Operations`

Mirror of `Mathlib.Data.EReal.Operations` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.EReal.Operations`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def EReal.neg : EReal → EReal
--|   negation on `EReal`
-- total

--| instance EReal.instNeg : Neg EReal

--| instance EReal.instSubNegZeroMonoid : SubNegZeroMonoid EReal

--| instance EReal.instInvolutiveNeg : InvolutiveNeg EReal

--| def EReal.negOrderIso : EReal ≃o ERealᵒᵈ
--|   Negation as an order reversing isomorphism on `EReal`.
-- total

--| def EReal.recENNReal.{u_1} {motive : EReal → Sort u_1} (coe : (x : ENNReal) → motive ↑x)
--|    (neg_coe : (x : ENNReal) → 0 < x → motive (-↑x)) (x : EReal) : motive x
--|   Induction principle for `EReal`s splitting into cases `↑(x : ℝ≥0∞)` and `-↑(x : ℝ≥0∞)`. In the
--|   latter case, we additionally assume `0 < x`.
-- total

--| instance EReal.instHasDistribNeg : HasDistribNeg EReal

/-! ## Tags of operations not declared in this module -/


-- Questionable: `⊤ - ⊤ = ⊥` and `⊥ - ⊥ = ⊥` (via `⊤ + ⊥ = ⊥`) are documented, but
-- they are indeterminate forms.
declare_well_defined (a b : EReal) : a - b if [a = ⊤ → b ≠ ⊤, a = ⊥ → b ≠ ⊥]
