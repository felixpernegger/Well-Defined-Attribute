module

public import FormalConjecturesForMathlib.Data.ZMod.Fp
import all FormalConjecturesForMathlib.Data.ZMod.Fp
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.ZMod.Fp`

Mirror of `FormalConjecturesForMathlib.Data.ZMod.Fp` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `FormalConjecturesForMathlib.Data.ZMod.Fp`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev 𝔽 (p n : ℕ) : Type
--|   `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$.
-- total

--| abbrev 𝔽₂ (n : ℕ) : Type
--|   `𝔽₂ n` is the vector space $\mathbb{F}_2^n$.
-- total

--| abbrev 𝔽₃ (n : ℕ) : Type
--|   `𝔽₃ n` is the vector space $\mathbb{F}_3^n$.
-- total

--| abbrev 𝔽₅ (n : ℕ) : Type
--|   `𝔽₅ n` is the vector space $\mathbb{F}_5^n$.
-- total

--| abbrev 𝔽₇ (n : ℕ) : Type
--|   `𝔽₇ n` is the vector space $\mathbb{F}_7^n$.
-- total

/-! ## Tags of operations not declared in this module -/
