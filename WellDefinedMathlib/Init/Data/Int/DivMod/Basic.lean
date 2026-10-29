module

public import Init.Data.Int.DivMod.Basic
import all Init.Data.Int.DivMod.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Int.Basic
public import WellDefinedMathlib.Init.Data.Nat.Div.Basic

/-!
# Well-definedness tags for `Init.Data.Int.DivMod.Basic`

Mirror of `Init.Data.Int.DivMod.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Int.DivMod.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Int.ediv : Int → Int → Int
--|   Integer division that uses the E-rounding convention. Usually accessed via the `/` operator.
--|   Division by zero is defined to be zero, rather than an error.
--|
--|   In the E-rounding convention (Euclidean division), `Int.emod x y` satisfies `0 ≤ Int.emod x y
--|   < Int.natAbs y` for `y ≠ 0` and `Int.ediv` is the unique function satisfying `Int.emod x y +
--|   (Int.ediv x y) * y = x` for `y ≠ 0`.
--|
--|   …
-- Questionable: rounding and `a / 0 = 0` are documented, but only exact division is the quotient.
-- trusted: false obligation, for a negative `a` the body needs `n.succ ∣ m` for `a = -(m+1)`, which
-- `b ∣ a` does not give
declare_well_defined trusted (a b : Int) : Int.ediv a b if [b ∣ a, b ≠ 0]

--| def Int.emod : Int → Int → Int
--|   Integer modulus that uses the E-rounding convention. Usually accessed via the `%` operator.
--|
--|   In the E-rounding convention (Euclidean division), `Int.emod x y` satisfies `0 ≤ Int.emod x y
--|   < Int.natAbs y` for `y ≠ 0` and `Int.ediv` is the unique function satisfying `Int.emod x y +
--|   (Int.ediv x y) * y = x` for `y ≠ 0`.
--|
--|   This function is overridden by the compiler with an efficient implementation. This definition
--|   …
-- Questionable: `a % 0 = a` is documented, but there is no remainder modulo `0`.
declare_well_defined (a b : Int) : Int.emod a b if b ≠ 0

--| instance Int.instDiv : Div Int

--| instance Int.instMod : Mod Int

--| def Int.divExact (x y : Int) (h : y ∣ x) : Int
--|   Division of two divisible integers. Division by `0` returns `0`.
--|
--|   This operation uses an optimized implementation, specialized for two divisible integers.
--|
--|   This function is overridden at runtime with an efficient implementation. This definition is
--|   the logical model.
--|
--|   …
-- `x / 0 = 0` for `x = 0`; `0 / 0` is junk.
declare_well_defined (x y : Int) (h : y ∣ x) : Int.divExact x y h if y ≠ 0

--| def Int.tdiv : Int → Int → Int
--|   Integer division using the T-rounding convention.
--|
--|   In [the T-rounding convention][t-rounding] (division with truncation), all rounding is towards
--|   zero. Division by 0 is defined to be 0. In this convention, `Int.tmod a b + b * (Int.tdiv a b)
--|   = a`.
--|
--|   [t-rounding]: https://dl.acm.org/doi/pdf/10.1145/128861.128862
--|   …
-- Questionable: only `b ≠ 0`: the rounding is in the name, unlike for `/`
-- (`Int.ediv`, which also needs `b ∣ a`).
-- trusted: false obligation, the body uses `Nat.div`, which needs divisibility, not just `b ≠ 0`
declare_well_defined trusted (a b : Int) : Int.tdiv a b if b ≠ 0

--| def Int.tmod : Int → Int → Int
--|   Integer modulo using the T-rounding convention.
--|
--|   In [the T-rounding convention][t-rounding] (division with truncation), all rounding is towards
--|   zero. Division by 0 is defined to be 0 and `Int.tmod a 0 = a`.
--|
--|   In this convention, `Int.tmod a b + b * (Int.tdiv a b) = a`. Additionally, `Int.natAbs
--|   (Int.tmod a b) = Int.natAbs a % Int.natAbs b`, and when `b` does not divide `a`, `Int.tmod a
--|   …
-- Questionable: `Int.tmod a 0 = a` is documented.
declare_well_defined (a b : Int) : Int.tmod a b if b ≠ 0

--| def Int.fdiv : Int → Int → Int
--|   Integer division using the F-rounding convention.
--|
--|   In the F-rounding convention (flooring division), `Int.fdiv x y` satisfies `Int.fdiv x y = ⌊x
--|   / y⌋` and `Int.fmod` is the unique function satisfying `Int.fmod x y + (Int.fdiv x y) * y =
--|   x`.
--|
--|   Examples:
--|   …
-- Questionable: only `b ≠ 0`, as for `Int.tdiv`.
-- trusted: false obligation, the body uses `Nat.div`, which needs divisibility, not just `b ≠ 0`
declare_well_defined trusted (a b : Int) : Int.fdiv a b if b ≠ 0

--| def Int.fmod : Int → Int → Int
--|   Integer modulus using the F-rounding convention.
--|
--|   In the F-rounding convention (flooring division), `Int.fdiv x y` satisfies `Int.fdiv x y = ⌊x
--|   / y⌋` and `Int.fmod` is the unique function satisfying `Int.fmod x y + (Int.fdiv x y) * y =
--|   x`.
--|
--|   Examples:
--|   …
-- Questionable: `Int.fmod a 0 = a` is documented.
declare_well_defined (a b : Int) : Int.fmod a b if b ≠ 0

--| def Int.bmod (x : Int) (m : Nat) : Int
--|   Balanced modulus.
--|
--|   This version of integer modulus uses the balanced rounding convention, which guarantees that
--|   `-m / 2 ≤ Int.bmod x m < m/2` for `m ≠ 0` and `Int.bmod x m` is congruent to `x` modulo `m`.
--|
--|   If `m = 0`, then `Int.bmod x m = x`.
--|
--|   …
-- Questionable: `Int.bmod x 0 = x` is documented.
-- trusted: false obligation, the body needs `2 ∣ m + 1` (via `Int.ediv`), not just `m ≠ 0`
declare_well_defined trusted (x : Int) (m : Nat) : Int.bmod x m if m ≠ 0

--| def Int.bdiv (x : Int) (m : Nat) : Int
--|   Balanced division.
--|
--|   This returns the unique integer so that `b * (Int.bdiv a b) + Int.bmod a b = a`.
--|
--|   Examples:
--|   * `(7 : Int).bdiv 0 = 0`
--|   * `(0 : Int).bdiv 7 = 0`
--|   …
-- Questionable: only `m ≠ 0`, as for `Int.tdiv`; `Int.bdiv x 0 = 0` is documented.
-- trusted: false obligation, the body `Int.bdiv` needs `↑m ∣ x` and `2 ∣ m + 1` (via `Int.ediv`),
-- not just `m ≠ 0`
declare_well_defined trusted (x : Int) (m : Nat) : Int.bdiv x m if m ≠ 0

/-! ## Tags of operations not declared in this module -/
