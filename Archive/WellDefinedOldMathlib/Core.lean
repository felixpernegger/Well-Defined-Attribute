import WellDefinedOld
import Batteries.Data.List.Basic
import WellDefinedOldMathlib.Init.Core
import WellDefinedOldMathlib.Init.Data.Array.Attach
import WellDefinedOldMathlib.Init.Data.Array.Basic
import WellDefinedOldMathlib.Init.Data.Array.BasicAux
import WellDefinedOldMathlib.Init.Data.Array.BinSearch
import WellDefinedOldMathlib.Init.Data.Array.DecidableEq
import WellDefinedOldMathlib.Init.Data.Array.FinRange
import WellDefinedOldMathlib.Init.Data.Array.GetLit
import WellDefinedOldMathlib.Init.Data.Array.InsertionSort
import WellDefinedOldMathlib.Init.Data.Array.Lemmas
import WellDefinedOldMathlib.Init.Data.Array.Lex.Basic
import WellDefinedOldMathlib.Init.Data.Array.MinMax
import WellDefinedOldMathlib.Init.Data.Array.OfFn
import WellDefinedOldMathlib.Init.Data.Array.QSort.Basic
import WellDefinedOldMathlib.Init.Data.Array.Set
import WellDefinedOldMathlib.Init.Data.Array.Sort.Basic
import WellDefinedOldMathlib.Init.Data.Array.Subarray.Split
import WellDefinedOldMathlib.Init.Data.Array.Subarray
import WellDefinedOldMathlib.Init.Data.Bool
import WellDefinedOldMathlib.Init.Data.Cast
import WellDefinedOldMathlib.Init.Data.Char.Basic
import WellDefinedOldMathlib.Init.Data.Char.Lemmas
import WellDefinedOldMathlib.Init.Data.Char.Ordinal
import WellDefinedOldMathlib.Init.Data.Fin.Basic
import WellDefinedOldMathlib.Init.Data.Fin.Fold
import WellDefinedOldMathlib.Init.Data.Fin.Iterate
import WellDefinedOldMathlib.Init.Data.Fin.Lemmas
import WellDefinedOldMathlib.Init.Data.Fin.Log2
import WellDefinedOldMathlib.Init.Data.Fin.OverflowAware
import WellDefinedOldMathlib.Init.Data.Function
import WellDefinedOldMathlib.Init.Data.Int.Basic
import WellDefinedOldMathlib.Init.Data.Int.Bitwise.Basic
import WellDefinedOldMathlib.Init.Data.Int.DivMod.Basic
import WellDefinedOldMathlib.Init.Data.Int.Gcd
import WellDefinedOldMathlib.Init.Data.Int.OfNat
import WellDefinedOldMathlib.Init.Data.Int.Repr
import WellDefinedOldMathlib.Init.Data.List.Attach
import WellDefinedOldMathlib.Init.Data.List.Basic
import WellDefinedOldMathlib.Init.Data.List.BasicAux
import WellDefinedOldMathlib.Init.Data.List.Control
import WellDefinedOldMathlib.Init.Data.List.ControlImpl
import WellDefinedOldMathlib.Init.Data.List.FinRange
import WellDefinedOldMathlib.Init.Data.List.Impl
import WellDefinedOldMathlib.Init.Data.List.Lemmas
import WellDefinedOldMathlib.Init.Data.List.MapIdx
import WellDefinedOldMathlib.Init.Data.List.MinMaxIdx
import WellDefinedOldMathlib.Init.Data.List.MinMaxOn
import WellDefinedOldMathlib.Init.Data.List.Monadic
import WellDefinedOldMathlib.Init.Data.List.OfFn
import WellDefinedOldMathlib.Init.Data.List.Scan.Basic
import WellDefinedOldMathlib.Init.Data.List.Sort.Basic
import WellDefinedOldMathlib.Init.Data.List.Sort.Impl
import WellDefinedOldMathlib.Init.Data.List.SplitOn.Basic
import WellDefinedOldMathlib.Init.Data.List.ToArrayImpl
import WellDefinedOldMathlib.Init.Data.Nat.Basic
import WellDefinedOldMathlib.Init.Data.Nat.Bitwise.Basic
import WellDefinedOldMathlib.Init.Data.Nat.Bitwise.Lemmas
import WellDefinedOldMathlib.Init.Data.Nat.Control
import WellDefinedOldMathlib.Init.Data.Nat.Coprime
import WellDefinedOldMathlib.Init.Data.Nat.Div.Basic
import WellDefinedOldMathlib.Init.Data.Nat.Fold
import WellDefinedOldMathlib.Init.Data.Nat.Gcd
import WellDefinedOldMathlib.Init.Data.Nat.Lcm
import WellDefinedOldMathlib.Init.Data.Nat.Lemmas
import WellDefinedOldMathlib.Init.Data.Nat.Log2
import WellDefinedOldMathlib.Init.Data.Nat.PowMod
import WellDefinedOldMathlib.Init.Data.Nat.Power2.Basic
import WellDefinedOldMathlib.Init.Data.Nat.Sqrt.Basic
import WellDefinedOldMathlib.Init.Data.Nat.ToString
import WellDefinedOldMathlib.Init.Data.Option.Attach
import WellDefinedOldMathlib.Init.Data.Option.Basic
import WellDefinedOldMathlib.Init.Data.Option.BasicAux
import WellDefinedOldMathlib.Init.Data.Option.Instances
import WellDefinedOldMathlib.Init.Data.Option.Lemmas
import WellDefinedOldMathlib.Init.Data.Ord.Basic
import WellDefinedOldMathlib.Init.Data.Order.MinMaxOn
import WellDefinedOldMathlib.Init.Data.Order.Ord
import WellDefinedOldMathlib.Init.Data.Prod
import WellDefinedOldMathlib.Init.Data.Range.Basic
import WellDefinedOldMathlib.Init.Data.Range.Polymorphic.Basic
import WellDefinedOldMathlib.Init.Data.Range.Polymorphic.PRange
import WellDefinedOldMathlib.Init.Data.Rat.Basic
import WellDefinedOldMathlib.Init.Data.Rat.Lemmas
import WellDefinedOldMathlib.Init.Data.String.Basic
import WellDefinedOldMathlib.Init.Data.String.Bootstrap
import WellDefinedOldMathlib.Init.Data.String.Defs
import WellDefinedOldMathlib.Init.Data.String.Extra
import WellDefinedOldMathlib.Init.Data.String.Legacy
import WellDefinedOldMathlib.Init.Data.String.Length
import WellDefinedOldMathlib.Init.Data.String.Modify
import WellDefinedOldMathlib.Init.Data.String.Search
import WellDefinedOldMathlib.Init.Data.String.Substring
import WellDefinedOldMathlib.Init.Data.String.TakeDrop
import WellDefinedOldMathlib.Init.Data.Sum.Basic
import WellDefinedOldMathlib.Init.Data.Vector.Algebra
import WellDefinedOldMathlib.Init.Data.Vector.Attach
import WellDefinedOldMathlib.Init.Data.Vector.Basic
import WellDefinedOldMathlib.Init.Data.Vector.FinRange
import WellDefinedOldMathlib.Init.Data.Vector.OfFn
import WellDefinedOldMathlib.Init.GetElem
import WellDefinedOldMathlib.Init.Prelude
import WellDefinedOldMathlib.Init.Util

/-!
# Well-definedness tags for declarations outside of the mirrored libraries

The import block is generated by `Archive/scripts/mirror.py`: `WellDefinedOld`, the unmirrored modules
tagged here (`CORE_EXTRA_IMPORTS`) and the mirror of every core module
(`WellDefinedOldMathlib.Init.…`, `WellDefinedOldMathlib.Std.…`), so every module of the mirror of
Mathlib, which imports this one, sees the tags of core. The rest is edited by hand and
holds the tags whose home (see `WellDefined.Mirror`) is not a module of a mirrored library, i.e.
which only mention declarations of `Lean`, Batteries, …; `#well_defined_home` prints
`WellDefinedOldMathlib.Core` for them.
-/

open WellDefined

/-! ## Batteries -/

-- Panics on `[]` (value `default`).
declare_well_defined {α : Type _} [Inhabited α] [Max α] (xs : List α) : xs.max! if xs ≠ []

-- Panics on `[]` (value `default`).
declare_well_defined {α : Type _} [Inhabited α] [Min α] (xs : List α) : xs.min! if xs ≠ []

-- Questionable: out of bounds, `swapAt` documentedly returns `v` and leaves `xs` unchanged.
declare_well_defined {α : Type _} (xs : List α) (i : Nat) (v : α) : xs.swapAt i v if
    i < xs.length

-- Questionable: out of bounds, `swap` documentedly returns `l` unchanged.
declare_well_defined {α : Type _} (l : List α) (i j : Nat) : l.swap i j if
    [i < l.length, j < l.length]
