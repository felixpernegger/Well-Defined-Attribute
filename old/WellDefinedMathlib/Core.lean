import WellDefinedOld

/-!
# Well-definedness tags for declarations outside of Mathlib

Tags whose home (see `WellDefined.Mirror`) is not a Mathlib module, i.e. which only mention
declarations of core, `Std`, Batteries, …. Unlike the rest of `WellDefinedMathlib`, this module
does not mirror anything and is edited by hand; every module of the mirror imports it.
`#well_defined_home` prints `WellDefinedMathlib.Core` for the tags that belong here.
-/

open WellDefined

-- Truncated division: `a / b` rounds down, and `a / 0 = 0`.
declare_well_defined (a b : Nat) : a / b if [b ∣ a, b ≠ 0]

-- Truncated subtraction: `a - b = 0` for `a < b`.
declare_well_defined (a b : Nat) : a - b if b ≤ a

-- Euclidean division (`Int.ediv`) rounds, and `a / 0 = 0`.
declare_well_defined (a b : Int) : a / b if [b ∣ a, b ≠ 0]
