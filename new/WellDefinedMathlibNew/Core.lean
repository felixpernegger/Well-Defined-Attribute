import WellDefined
import Batteries.Data.List.Basic
import WellDefinedMathlibNew.Init.Core
import WellDefinedMathlibNew.Init.Data.Array.Attach
import WellDefinedMathlibNew.Init.Data.Array.Basic
import WellDefinedMathlibNew.Init.Data.Array.BasicAux
import WellDefinedMathlibNew.Init.Data.Array.BinSearch
import WellDefinedMathlibNew.Init.Data.Array.DecidableEq
import WellDefinedMathlibNew.Init.Data.Array.FinRange
import WellDefinedMathlibNew.Init.Data.Array.GetLit
import WellDefinedMathlibNew.Init.Data.Array.InsertionSort
import WellDefinedMathlibNew.Init.Data.Array.Lemmas
import WellDefinedMathlibNew.Init.Data.Array.Lex.Basic
import WellDefinedMathlibNew.Init.Data.Array.MinMax
import WellDefinedMathlibNew.Init.Data.Array.OfFn
import WellDefinedMathlibNew.Init.Data.Array.QSort.Basic
import WellDefinedMathlibNew.Init.Data.Array.Set
import WellDefinedMathlibNew.Init.Data.Array.Sort.Basic
import WellDefinedMathlibNew.Init.Data.Array.Subarray.Split
import WellDefinedMathlibNew.Init.Data.Array.Subarray
import WellDefinedMathlibNew.Init.Data.Bool
import WellDefinedMathlibNew.Init.Data.Cast
import WellDefinedMathlibNew.Init.Data.Char.Basic
import WellDefinedMathlibNew.Init.Data.Char.Lemmas
import WellDefinedMathlibNew.Init.Data.Char.Ordinal
import WellDefinedMathlibNew.Init.Data.Fin.Basic
import WellDefinedMathlibNew.Init.Data.Fin.Fold
import WellDefinedMathlibNew.Init.Data.Fin.Iterate
import WellDefinedMathlibNew.Init.Data.Fin.Lemmas
import WellDefinedMathlibNew.Init.Data.Fin.Log2
import WellDefinedMathlibNew.Init.Data.Fin.OverflowAware
import WellDefinedMathlibNew.Init.Data.Function
import WellDefinedMathlibNew.Init.Data.Int.Basic
import WellDefinedMathlibNew.Init.Data.Int.Bitwise.Basic
import WellDefinedMathlibNew.Init.Data.Int.DivMod.Basic
import WellDefinedMathlibNew.Init.Data.Int.Gcd
import WellDefinedMathlibNew.Init.Data.Int.OfNat
import WellDefinedMathlibNew.Init.Data.Int.Repr
import WellDefinedMathlibNew.Init.Data.List.Attach
import WellDefinedMathlibNew.Init.Data.List.Basic
import WellDefinedMathlibNew.Init.Data.List.BasicAux
import WellDefinedMathlibNew.Init.Data.List.Control
import WellDefinedMathlibNew.Init.Data.List.ControlImpl
import WellDefinedMathlibNew.Init.Data.List.FinRange
import WellDefinedMathlibNew.Init.Data.List.Impl
import WellDefinedMathlibNew.Init.Data.List.Lemmas
import WellDefinedMathlibNew.Init.Data.List.MapIdx
import WellDefinedMathlibNew.Init.Data.List.MinMaxIdx
import WellDefinedMathlibNew.Init.Data.List.MinMaxOn
import WellDefinedMathlibNew.Init.Data.List.Monadic
import WellDefinedMathlibNew.Init.Data.List.OfFn
import WellDefinedMathlibNew.Init.Data.List.Scan.Basic
import WellDefinedMathlibNew.Init.Data.List.Sort.Basic
import WellDefinedMathlibNew.Init.Data.List.Sort.Impl
import WellDefinedMathlibNew.Init.Data.List.SplitOn.Basic
import WellDefinedMathlibNew.Init.Data.List.ToArrayImpl
import WellDefinedMathlibNew.Init.Data.Nat.Basic
import WellDefinedMathlibNew.Init.Data.Nat.Bitwise.Basic
import WellDefinedMathlibNew.Init.Data.Nat.Bitwise.Lemmas
import WellDefinedMathlibNew.Init.Data.Nat.Control
import WellDefinedMathlibNew.Init.Data.Nat.Coprime
import WellDefinedMathlibNew.Init.Data.Nat.Div.Basic
import WellDefinedMathlibNew.Init.Data.Nat.Fold
import WellDefinedMathlibNew.Init.Data.Nat.Gcd
import WellDefinedMathlibNew.Init.Data.Nat.Lcm
import WellDefinedMathlibNew.Init.Data.Nat.Lemmas
import WellDefinedMathlibNew.Init.Data.Nat.Log2
import WellDefinedMathlibNew.Init.Data.Nat.PowMod
import WellDefinedMathlibNew.Init.Data.Nat.Power2.Basic
import WellDefinedMathlibNew.Init.Data.Nat.Sqrt.Basic
import WellDefinedMathlibNew.Init.Data.Nat.ToString
import WellDefinedMathlibNew.Init.Data.Option.Attach
import WellDefinedMathlibNew.Init.Data.Option.Basic
import WellDefinedMathlibNew.Init.Data.Option.BasicAux
import WellDefinedMathlibNew.Init.Data.Option.Instances
import WellDefinedMathlibNew.Init.Data.Option.Lemmas
import WellDefinedMathlibNew.Init.Data.Ord.Basic
import WellDefinedMathlibNew.Init.Data.Order.MinMaxOn
import WellDefinedMathlibNew.Init.Data.Order.Ord
import WellDefinedMathlibNew.Init.Data.Prod
import WellDefinedMathlibNew.Init.Data.Range.Basic
import WellDefinedMathlibNew.Init.Data.Range.Polymorphic.Basic
import WellDefinedMathlibNew.Init.Data.Range.Polymorphic.PRange
import WellDefinedMathlibNew.Init.Data.Rat.Basic
import WellDefinedMathlibNew.Init.Data.Rat.Lemmas
import WellDefinedMathlibNew.Init.Data.String.Basic
import WellDefinedMathlibNew.Init.Data.String.Bootstrap
import WellDefinedMathlibNew.Init.Data.String.Defs
import WellDefinedMathlibNew.Init.Data.String.Extra
import WellDefinedMathlibNew.Init.Data.String.Legacy
import WellDefinedMathlibNew.Init.Data.String.Length
import WellDefinedMathlibNew.Init.Data.String.Modify
import WellDefinedMathlibNew.Init.Data.String.Search
import WellDefinedMathlibNew.Init.Data.String.Substring
import WellDefinedMathlibNew.Init.Data.String.TakeDrop
import WellDefinedMathlibNew.Init.Data.Sum.Basic
import WellDefinedMathlibNew.Init.Data.Vector.Algebra
import WellDefinedMathlibNew.Init.Data.Vector.Attach
import WellDefinedMathlibNew.Init.Data.Vector.Basic
import WellDefinedMathlibNew.Init.Data.Vector.FinRange
import WellDefinedMathlibNew.Init.Data.Vector.OfFn
import WellDefinedMathlibNew.Init.GetElem
import WellDefinedMathlibNew.Init.Prelude
import WellDefinedMathlibNew.Init.Util

/-!
# Well-definedness tags for declarations outside of the mirrored libraries

The import block is generated by `old/scripts/mirror.py`: `WellDefined`, the unmirrored modules
tagged here (`CORE_EXTRA_IMPORTS`) and the mirror of every core module
(`WellDefinedMathlibNew.Init.…`, `WellDefinedMathlibNew.Std.…`), so every module of the mirror of
Mathlib, which imports this one, sees the tags of core. The rest is edited by hand and
holds the tags whose home (see `WellDefined.Mirror`) is not a module of a mirrored library, i.e.
which only mention declarations of `Lean`, Batteries, …; `#well_defined_home` prints
`WellDefinedMathlibNew.Core` for them.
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
