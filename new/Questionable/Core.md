# Questionable tags: core (`Init`, `Std`)

See `README.md` for the rule and the entry format.

## Stated conventions tagged as junk

Edge-case values that core defines and documents on purpose, such as `a % 0 = a`,
`Nat.pred 0 = 0` or `[].tail = []`. They are mathematically consistent conventions, but by the
restrictive review rule a statement that relies on them may not say what it seems to say.

- `Nat.sub` ([mirror](../WellDefinedMathlibNew/Init/Prelude.lean)): tagged `b ≤ a`. Truncation at
  `0` is documented and often intended (`n - 1` as a predecessor). Alternative: drop the tag and
  rely on statements being written with it in mind.
- `Nat.div` ([mirror](../WellDefinedMathlibNew/Init/Data/Nat/Div/Basic.lean)): tagged
  `[b ∣ a, b ≠ 0]`. Rounding down is documented and is the intended meaning when `/` is used as
  the quotient (the miniF2F bucket "intended truncation"). Alternative: only `b ≠ 0`.
- `Int.ediv` ([mirror](../WellDefinedMathlibNew/Init/Data/Int/DivMod/Basic.lean)): tagged
  `[b ∣ a, b ≠ 0]`, as for `Nat.div`.
- `Nat.pred` ([mirror](../WellDefinedMathlibNew/Init/Prelude.lean)): tagged `0 < n`.
  `Nat.pred 0 = 0` is documented.
- `Nat.mod` and `Nat.modCore` ([mirror](../WellDefinedMathlibNew/Init/Prelude.lean)): tagged
  `0 < b`. `a % 0 = a` is documented and consistent with `a = (a / b) * b + a % b`. Alternative:
  drop the tag (a common, deliberate convention).
- `List.set` ([mirror](../WellDefinedMathlibNew/Init/Prelude.lean)): tagged `n < l.length`. An
  out-of-bounds `set` documentedly returns the list unchanged.
- `Array.extract` ([mirror](../WellDefinedMathlibNew/Init/Prelude.lean)): tagged
  `[start ≤ stop, stop ≤ as.size]`. Clamping `stop` to the size, and returning `#[]` for
  `start ≥ stop`, are documented; `as.extract i n` with too large an `n` is a common idiom for
  "the rest". Alternative: only `start ≤ stop`.
- `Int.toNat` ([mirror](../WellDefinedMathlibNew/Init/Data/Int/Basic.lean)): tagged `0 ≤ n`.
  Negative numbers are documentedly sent to `0`, a truncation like that of `Nat.sub`.
- `Int.emod`, `Int.tmod`, `Int.fmod`, `Int.bmod`
  ([mirror](../WellDefinedMathlibNew/Init/Data/Int/DivMod/Basic.lean)): tagged `≠ 0`. `a % 0 = a`
  is documented, as for `Nat.mod`.
- `Nat.log2` ([mirror](../WellDefinedMathlibNew/Init/Data/Nat/Log2.lean)): tagged `n ≠ 0`. The
  docstring defines `⌊max 0 (log₂ n)⌋`, so `Nat.log2 0 = 0` is stated.
- `Nat.powMod` ([mirror](../WellDefinedMathlibNew/Init/Data/Nat/PowMod.lean)): tagged `m ≠ 0`, since
  it is `b ^ e % m` and inherits the convention of `%`.
- `Fin.div`, `Fin.mod`, `Fin.modn`, `Fin.log2` ([mirror](../WellDefinedMathlibNew/Init/Data/Fin/Basic.lean),
  [`Fin.log2`](../WellDefinedMathlibNew/Init/Data/Fin/Log2.lean)): tagged like `Nat.div`, `Nat.mod`
  and `Nat.log2`, whose values they compute.
- `List.tail`, `List.dropLast`, `List.modifyHead` ([mirror](../WellDefinedMathlibNew/Init/Data/List/Basic.lean)):
  tagged `l ≠ []`. On `[]` they documentedly return `[]`.
- `List.modify`, `List.modifyTailIdx`, `List.insertIdx`, `List.eraseIdx`
  ([mirror](../WellDefinedMathlibNew/Init/Data/List/Basic.lean)): tagged with the index in bounds.
  Out of bounds they documentedly leave the list unchanged, as `List.set` does.
- `List.extract` ([mirror](../WellDefinedMathlibNew/Init/Data/List/Basic.lean)): tagged
  `[start ≤ stop, stop ≤ l.length]`, as for `Array.extract`.
- `Array.pop`, `Vector.pop`, `Vector.tail`, `Subarray.popFront`
  ([Array](../WellDefinedMathlibNew/Init/Data/Array/Basic.lean),
  [Vector](../WellDefinedMathlibNew/Init/Data/Vector/Basic.lean),
  [Subarray](../WellDefinedMathlibNew/Init/Data/Array/Subarray.lean)): tagged as non-empty. On an
  empty input they return it unchanged, as `List.tail` does.
- `Array.modify`, `Array.modifyOp`, `Array.swapIfInBounds`, `Array.eraseIdxIfInBounds`,
  `Array.insertIdxIfInBounds`, `Array.setIfInBounds`, `Vector.setIfInBounds`
  ([Array](../WellDefinedMathlibNew/Init/Data/Array/Basic.lean),
  [`Array.setIfInBounds`](../WellDefinedMathlibNew/Init/Data/Array/Set.lean),
  [Vector](../WellDefinedMathlibNew/Init/Data/Vector/Basic.lean)): tagged with the indices in
  bounds. Out of bounds they documentedly leave the input unchanged; the `IfInBounds` names even
  advertise this.
- `List.swapAt`, `List.swap` (Batteries, [mirror](../WellDefinedMathlibNew/Core.lean)): tagged
  with the indices in bounds. Out of bounds they documentedly leave the list unchanged (`swapAt`
  returns `v` as the displaced element), as `List.set` does.
- `Vector.extract`, `Array.toSubarray` ([Vector](../WellDefinedMathlibNew/Init/Data/Vector/Basic.lean),
  [Subarray](../WellDefinedMathlibNew/Init/Data/Array/Subarray.lean)): tagged with valid bounds, as for
  `Array.extract`.
- `Array.binSearch`, `Array.binSearchContains`, `Array.binInsert`
  ([mirror](../WellDefinedMathlibNew/Init/Data/Array/BinSearch.lean)): tagged "sorted by `lt`",
  stated as `as.toList.Pairwise fun a b ↦ lt b a = false`. The docstrings require it but nothing
  checks it, and the result on an unsorted array is unspecified. For `binSearch` with `lo`/`hi`,
  only the searched range needs to be sorted; the tag asks for the whole array (restrictive).

Not tagged, because the edge case is a legitimate value rather than junk: `List.take`,
`List.drop` and `List.splitAt` beyond the length (they take or drop at most `n` elements),
`List.zip` (truncates to the shorter list), `List.erase`/`List.replace` of an absent element (a
no-op), and `List.rotateLeft`/`List.rotateRight` (cyclic by definition).

## Wrap-around of `Fin`

`Fin n` arithmetic is documentedly modular, which is the intended meaning when `Fin n` stands for
`ZMod n`. When `Fin n` is meant as `{0, …, n-1}`, the wrap-around is junk. These are tagged
with "no wrap-around":

- `Fin.ofNat`, `Fin.add`, `Fin.mul`, `Fin.sub`, `Fin.lor`, `Fin.xor`, `Fin.shiftLeft`
  ([mirror](../WellDefinedMathlibNew/Init/Data/Fin/Basic.lean)).
- `Fin.intCast`, `Fin.npow` ([mirror](../WellDefinedMathlibNew/Init/Data/Fin/Lemmas.lean)).

Alternative: drop these tags, since modular arithmetic is the documented meaning.

## Rounding

- `Int.tdiv`, `Int.fdiv`, `Int.bdiv` ([mirror](../WellDefinedMathlibNew/Init/Data/Int/DivMod/Basic.lean)):
  tagged only `≠ 0`. Their names state the rounding convention, so a statement using them means
  the rounded quotient. `/` (`Nat.div`, `Int.ediv`) also needs exact division, because the
  rounding is hidden behind the notation. Alternative: treat all of them alike.

## Other
