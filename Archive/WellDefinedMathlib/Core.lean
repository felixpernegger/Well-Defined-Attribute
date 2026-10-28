import WellDefinedOld
import Batteries.Data.List.Basic
import WellDefinedMathlib.Init.Core
import WellDefinedMathlib.Init.Data.Array.Attach
import WellDefinedMathlib.Init.Data.Array.Basic
import WellDefinedMathlib.Init.Data.Array.BasicAux
import WellDefinedMathlib.Init.Data.Array.BinSearch
import WellDefinedMathlib.Init.Data.Array.DecidableEq
import WellDefinedMathlib.Init.Data.Array.FinRange
import WellDefinedMathlib.Init.Data.Array.GetLit
import WellDefinedMathlib.Init.Data.Array.InsertionSort
import WellDefinedMathlib.Init.Data.Array.Lemmas
import WellDefinedMathlib.Init.Data.Array.Lex.Basic
import WellDefinedMathlib.Init.Data.Array.MinMax
import WellDefinedMathlib.Init.Data.Array.OfFn
import WellDefinedMathlib.Init.Data.Array.QSort.Basic
import WellDefinedMathlib.Init.Data.Array.Set
import WellDefinedMathlib.Init.Data.Array.Sort.Basic
import WellDefinedMathlib.Init.Data.Array.Subarray.Split
import WellDefinedMathlib.Init.Data.Array.Subarray
import WellDefinedMathlib.Init.Data.Bool
import WellDefinedMathlib.Init.Data.Cast
import WellDefinedMathlib.Init.Data.Char.Basic
import WellDefinedMathlib.Init.Data.Char.Lemmas
import WellDefinedMathlib.Init.Data.Char.Ordinal
import WellDefinedMathlib.Init.Data.Fin.Basic
import WellDefinedMathlib.Init.Data.Fin.Fold
import WellDefinedMathlib.Init.Data.Fin.Iterate
import WellDefinedMathlib.Init.Data.Fin.Lemmas
import WellDefinedMathlib.Init.Data.Fin.Log2
import WellDefinedMathlib.Init.Data.Fin.OverflowAware
import WellDefinedMathlib.Init.Data.Function
import WellDefinedMathlib.Init.Data.Int.Basic
import WellDefinedMathlib.Init.Data.Int.Bitwise.Basic
import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
import WellDefinedMathlib.Init.Data.Int.Gcd
import WellDefinedMathlib.Init.Data.Int.OfNat
import WellDefinedMathlib.Init.Data.Int.Repr
import WellDefinedMathlib.Init.Data.List.Attach
import WellDefinedMathlib.Init.Data.List.Basic
import WellDefinedMathlib.Init.Data.List.BasicAux
import WellDefinedMathlib.Init.Data.List.Control
import WellDefinedMathlib.Init.Data.List.ControlImpl
import WellDefinedMathlib.Init.Data.List.FinRange
import WellDefinedMathlib.Init.Data.List.Impl
import WellDefinedMathlib.Init.Data.List.Lemmas
import WellDefinedMathlib.Init.Data.List.MapIdx
import WellDefinedMathlib.Init.Data.List.MinMaxIdx
import WellDefinedMathlib.Init.Data.List.MinMaxOn
import WellDefinedMathlib.Init.Data.List.Monadic
import WellDefinedMathlib.Init.Data.List.OfFn
import WellDefinedMathlib.Init.Data.List.Scan.Basic
import WellDefinedMathlib.Init.Data.List.Sort.Basic
import WellDefinedMathlib.Init.Data.List.Sort.Impl
import WellDefinedMathlib.Init.Data.List.SplitOn.Basic
import WellDefinedMathlib.Init.Data.List.ToArrayImpl
import WellDefinedMathlib.Init.Data.Nat.Basic
import WellDefinedMathlib.Init.Data.Nat.Bitwise.Basic
import WellDefinedMathlib.Init.Data.Nat.Bitwise.Lemmas
import WellDefinedMathlib.Init.Data.Nat.Control
import WellDefinedMathlib.Init.Data.Nat.Coprime
import WellDefinedMathlib.Init.Data.Nat.Div.Basic
import WellDefinedMathlib.Init.Data.Nat.Fold
import WellDefinedMathlib.Init.Data.Nat.Gcd
import WellDefinedMathlib.Init.Data.Nat.Lcm
import WellDefinedMathlib.Init.Data.Nat.Lemmas
import WellDefinedMathlib.Init.Data.Nat.Log2
import WellDefinedMathlib.Init.Data.Nat.PowMod
import WellDefinedMathlib.Init.Data.Nat.Power2.Basic
import WellDefinedMathlib.Init.Data.Nat.Sqrt.Basic
import WellDefinedMathlib.Init.Data.Nat.ToString
import WellDefinedMathlib.Init.Data.Option.Attach
import WellDefinedMathlib.Init.Data.Option.Basic
import WellDefinedMathlib.Init.Data.Option.BasicAux
import WellDefinedMathlib.Init.Data.Option.Instances
import WellDefinedMathlib.Init.Data.Option.Lemmas
import WellDefinedMathlib.Init.Data.Ord.Basic
import WellDefinedMathlib.Init.Data.Order.MinMaxOn
import WellDefinedMathlib.Init.Data.Order.Ord
import WellDefinedMathlib.Init.Data.Prod
import WellDefinedMathlib.Init.Data.Range.Basic
import WellDefinedMathlib.Init.Data.Range.Polymorphic.Basic
import WellDefinedMathlib.Init.Data.Range.Polymorphic.PRange
import WellDefinedMathlib.Init.Data.Rat.Basic
import WellDefinedMathlib.Init.Data.Rat.Lemmas
import WellDefinedMathlib.Init.Data.String.Basic
import WellDefinedMathlib.Init.Data.String.Bootstrap
import WellDefinedMathlib.Init.Data.String.Defs
import WellDefinedMathlib.Init.Data.String.Extra
import WellDefinedMathlib.Init.Data.String.Legacy
import WellDefinedMathlib.Init.Data.String.Length
import WellDefinedMathlib.Init.Data.String.Modify
import WellDefinedMathlib.Init.Data.String.Search
import WellDefinedMathlib.Init.Data.String.Substring
import WellDefinedMathlib.Init.Data.String.TakeDrop
import WellDefinedMathlib.Init.Data.Sum.Basic
import WellDefinedMathlib.Init.Data.Vector.Algebra
import WellDefinedMathlib.Init.Data.Vector.Attach
import WellDefinedMathlib.Init.Data.Vector.Basic
import WellDefinedMathlib.Init.Data.Vector.FinRange
import WellDefinedMathlib.Init.Data.Vector.OfFn
import WellDefinedMathlib.Init.GetElem
import WellDefinedMathlib.Init.Prelude
import WellDefinedMathlib.Init.Util

/-!
# Well-definedness tags for declarations outside of the mirrored libraries

The import block is generated by `Archive/scripts/mirror.py`: `WellDefinedOld`, the unmirrored modules
tagged here (`CORE_EXTRA_IMPORTS`) and the mirror of every core module
(`WellDefinedMathlib.Init.…`, `WellDefinedMathlib.Std.…`), so every module of the mirror of
Mathlib, which imports this one, sees the tags of core. The rest is edited by hand and
holds the tags whose home (see `WellDefined.Mirror`) is not a module of a mirrored library, i.e.
which only mention declarations of `Lean`, Batteries, …; `#well_defined_home` prints
`WellDefinedMathlib.Core` for them.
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
