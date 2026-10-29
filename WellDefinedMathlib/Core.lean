module

public import WellDefined
public import Batteries.Data.List.Basic
public import WellDefinedMathlib.Init.Core
public import WellDefinedMathlib.Init.Data.Array.Attach
public import WellDefinedMathlib.Init.Data.Array.Basic
public import WellDefinedMathlib.Init.Data.Array.BasicAux
public import WellDefinedMathlib.Init.Data.Array.BinSearch
public import WellDefinedMathlib.Init.Data.Array.DecidableEq
public import WellDefinedMathlib.Init.Data.Array.FinRange
public import WellDefinedMathlib.Init.Data.Array.GetLit
public import WellDefinedMathlib.Init.Data.Array.InsertionSort
public import WellDefinedMathlib.Init.Data.Array.Lemmas
public import WellDefinedMathlib.Init.Data.Array.Lex.Basic
public import WellDefinedMathlib.Init.Data.Array.MinMax
public import WellDefinedMathlib.Init.Data.Array.OfFn
public import WellDefinedMathlib.Init.Data.Array.QSort.Basic
public import WellDefinedMathlib.Init.Data.Array.Set
public import WellDefinedMathlib.Init.Data.Array.Sort.Basic
public import WellDefinedMathlib.Init.Data.Array.Subarray.Split
public import WellDefinedMathlib.Init.Data.Array.Subarray
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Cast
public import WellDefinedMathlib.Init.Data.Char.Basic
public import WellDefinedMathlib.Init.Data.Char.Lemmas
public import WellDefinedMathlib.Init.Data.Char.Ordinal
public import WellDefinedMathlib.Init.Data.Fin.Basic
public import WellDefinedMathlib.Init.Data.Fin.Fold
public import WellDefinedMathlib.Init.Data.Fin.Iterate
public import WellDefinedMathlib.Init.Data.Fin.Lemmas
public import WellDefinedMathlib.Init.Data.Fin.Log2
public import WellDefinedMathlib.Init.Data.Fin.OverflowAware
public import WellDefinedMathlib.Init.Data.Function
public import WellDefinedMathlib.Init.Data.Int.Basic
public import WellDefinedMathlib.Init.Data.Int.Bitwise.Basic
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
public import WellDefinedMathlib.Init.Data.Int.Gcd
public import WellDefinedMathlib.Init.Data.Int.OfNat
public import WellDefinedMathlib.Init.Data.Int.Repr
public import WellDefinedMathlib.Init.Data.List.Attach
public import WellDefinedMathlib.Init.Data.List.Basic
public import WellDefinedMathlib.Init.Data.List.BasicAux
public import WellDefinedMathlib.Init.Data.List.Control
public import WellDefinedMathlib.Init.Data.List.ControlImpl
public import WellDefinedMathlib.Init.Data.List.FinRange
public import WellDefinedMathlib.Init.Data.List.Impl
public import WellDefinedMathlib.Init.Data.List.Lemmas
public import WellDefinedMathlib.Init.Data.List.MapIdx
public import WellDefinedMathlib.Init.Data.List.MinMaxIdx
public import WellDefinedMathlib.Init.Data.List.MinMaxOn
public import WellDefinedMathlib.Init.Data.List.Monadic
public import WellDefinedMathlib.Init.Data.List.OfFn
public import WellDefinedMathlib.Init.Data.List.Scan.Basic
public import WellDefinedMathlib.Init.Data.List.Sort.Basic
public import WellDefinedMathlib.Init.Data.List.Sort.Impl
public import WellDefinedMathlib.Init.Data.List.SplitOn.Basic
public import WellDefinedMathlib.Init.Data.List.ToArrayImpl
public import WellDefinedMathlib.Init.Data.Nat.Basic
public import WellDefinedMathlib.Init.Data.Nat.Bitwise.Basic
public import WellDefinedMathlib.Init.Data.Nat.Bitwise.Lemmas
public import WellDefinedMathlib.Init.Data.Nat.Control
public import WellDefinedMathlib.Init.Data.Nat.Coprime
public import WellDefinedMathlib.Init.Data.Nat.Div.Basic
public import WellDefinedMathlib.Init.Data.Nat.Fold
public import WellDefinedMathlib.Init.Data.Nat.Gcd
public import WellDefinedMathlib.Init.Data.Nat.Lcm
public import WellDefinedMathlib.Init.Data.Nat.Lemmas
public import WellDefinedMathlib.Init.Data.Nat.Log2
public import WellDefinedMathlib.Init.Data.Nat.PowMod
public import WellDefinedMathlib.Init.Data.Nat.Power2.Basic
public import WellDefinedMathlib.Init.Data.Nat.Sqrt.Basic
public import WellDefinedMathlib.Init.Data.Nat.ToString
public import WellDefinedMathlib.Init.Data.Option.Attach
public import WellDefinedMathlib.Init.Data.Option.Basic
public import WellDefinedMathlib.Init.Data.Option.BasicAux
public import WellDefinedMathlib.Init.Data.Option.Instances
public import WellDefinedMathlib.Init.Data.Option.Lemmas
public import WellDefinedMathlib.Init.Data.Ord.Basic
public import WellDefinedMathlib.Init.Data.Order.MinMaxOn
public import WellDefinedMathlib.Init.Data.Order.Ord
public import WellDefinedMathlib.Init.Data.Prod
public import WellDefinedMathlib.Init.Data.Range.Basic
public import WellDefinedMathlib.Init.Data.Range.Polymorphic.Basic
public import WellDefinedMathlib.Init.Data.Range.Polymorphic.PRange
public import WellDefinedMathlib.Init.Data.Rat.Basic
public import WellDefinedMathlib.Init.Data.Rat.Lemmas
public import WellDefinedMathlib.Init.Data.String.Basic
public import WellDefinedMathlib.Init.Data.String.Bootstrap
public import WellDefinedMathlib.Init.Data.String.Defs
public import WellDefinedMathlib.Init.Data.String.Extra
public import WellDefinedMathlib.Init.Data.String.Legacy
public import WellDefinedMathlib.Init.Data.String.Length
public import WellDefinedMathlib.Init.Data.String.Modify
public import WellDefinedMathlib.Init.Data.String.Search
public import WellDefinedMathlib.Init.Data.String.Substring
public import WellDefinedMathlib.Init.Data.String.TakeDrop
public import WellDefinedMathlib.Init.Data.Sum.Basic
public import WellDefinedMathlib.Init.Data.Vector.Algebra
public import WellDefinedMathlib.Init.Data.Vector.Attach
public import WellDefinedMathlib.Init.Data.Vector.Basic
public import WellDefinedMathlib.Init.Data.Vector.FinRange
public import WellDefinedMathlib.Init.Data.Vector.OfFn
public import WellDefinedMathlib.Init.GetElem
public import WellDefinedMathlib.Init.Prelude
public import WellDefinedMathlib.Init.Util

/-!
# Well-definedness tags for declarations outside of the mirrored libraries

The import block is generated by `scripts/mirror.py`: `WellDefined`, the unmirrored modules
tagged here (`CORE_EXTRA_IMPORTS`) and the mirror of every core module
(`WellDefinedMathlib.Init.…`, `WellDefinedMathlib.Std.…`), so every module of the mirror of
Mathlib, which imports this one, sees the tags of core. The rest is edited by hand and
holds the tags whose home (see `WellDefined.Mirror`) is not a module of a mirrored library, i.e.
which only mention declarations of `Lean`, Batteries, …; `#well_defined_home` prints
`WellDefinedMathlib.Core` for them.
-/

@[expose] public section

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
