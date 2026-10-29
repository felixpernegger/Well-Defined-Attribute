module

public import Init.Data.Fin.Iterate
import all Init.Data.Fin.Iterate
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Fin.Iterate`

Mirror of `Init.Data.Fin.Iterate` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Fin.Iterate`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Fin.hIterateFrom.{u_1} (P : Nat → Sort u_1) {n : Nat}
--|    (f : (i : Fin n) → P ↑i → P (↑i + 1)) (i : Nat) (ubnd : i ≤ n) (a : P i) : P n
--|   Applies an index-dependent function `f` to all of the values in `[i:n]`, starting at `i` with
--|   an initial accumulator `a`.
--|
--|   Concretely, `Fin.hIterateFrom P f i a` is equal to
--|   ```lean
--|     a |> f i |> f (i + 1) |> ... |> f (n - 1)
--|   ```
--|   …
-- total

--| def Fin.hIterate.{u_1} (P : Nat → Sort u_1) {n : Nat} (init : P 0)
--|    (f : (i : Fin n) → P ↑i → P (↑i + 1)) : P n
--|   Applies an index-dependent function to all the values less than the given bound `n`, starting
--|   at `0` with an accumulator.
--|
--|   Concretely, `Fin.hIterate P init f` is equal to
--|   ```lean
--|     init |> f 0 |> f 1 |> ... |> f (n-1)
--|   ```
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
