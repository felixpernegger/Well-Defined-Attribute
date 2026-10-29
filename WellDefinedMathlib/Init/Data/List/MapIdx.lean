module

public import Init.Data.List.MapIdx
import all Init.Data.List.MapIdx
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.OfFn
public import WellDefinedMathlib.Init.Data.Option.Attach

/-!
# Well-definedness tags for `Init.Data.List.MapIdx`

Mirror of `Init.Data.List.MapIdx` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.MapIdx`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.mapFinIdx.{u_1, u_2} {α : Type u_1} {β : Type u_2} (as : List α)
--|    (f : (i : Nat) → α → i < as.length → β) : List β
--|   Applies a function to each element of the list along with the index at which that element is
--|   found, returning the list of results. In addition to the index, the function is also provided
--|   with a proof that the index is valid.
--|
--|   `List.mapIdx` is a variant that does not provide the function with evidence that the index is
--|   valid.
-- total

--| def List.mapFinIdx.go.{u_1, u_2} {α : Type u_1} {β : Type u_2} (as : List α)
--|    (f : (i : Nat) → α → i < as.length → β) (bs : List α) (acc : Array β) :
--|    bs.length + acc.size = as.length → List β
--|   Auxiliary for `mapFinIdx`: `mapFinIdx.go [a₀, a₁, ...] acc = acc.toList ++ [f 0 a₀ ⋯, f 1 a₁
--|   ⋯, ...]`
-- total

--| def List.mapIdx.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Nat → α → β) (as : List α) :
--|    List β
--|   Applies a function to each element of the list along with the index at which that element is
--|   found, returning the list of results.
--|
--|   `List.mapFinIdx` is a variant that additionally provides the function with a proof that the
--|   index is valid.
-- total

--| def List.mapIdx.go.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : Nat → α → β) :
--|    List α → Array β → List β
--|   Auxiliary for `mapIdx`: `mapIdx.go [a₀, a₁, ...] acc = acc.toList ++ [f acc.size a₀, f
--|   (acc.size + 1) a₁, ...]`
-- total

--| def List.mapFinIdxM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    {β : Type u_1} [Monad m] (as : List α) (f : (i : Nat) → α → i < as.length → m β) :
--|    m (List β)
--|   Applies a monadic function to each element of the list along with the index at which that
--|   element is found, returning the list of results. In addition to the index, the function is
--|   also provided with a proof that the index is valid.
--|
--|   `List.mapIdxM` is a variant that does not provide the function with evidence that the index is
--|   valid.
-- skip: monadic

--| def List.mapFinIdxM.go.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    {β : Type u_1} [Monad m] (as : List α) (f : (i : Nat) → α → i < as.length → m β)
--|    (bs : List α) (acc : Array β) : bs.length + acc.size = as.length → m (List β)
--|   Auxiliary for `mapFinIdxM`: `mapFinIdxM.go [a₀, a₁, ...] acc = acc.toList ++ [f 0 a₀ ⋯, f 1 a₁
--|   ⋯, ...]`
-- skip: monadic

--| def List.mapIdxM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    [Monad m] (f : Nat → α → m β) (as : List α) : m (List β)
--|   Applies a monadic function to each element of the list along with the index at which that
--|   element is found, returning the list of results.
--|
--|   `List.mapFinIdxM` is a variant that additionally provides the function with a proof that the
--|   index is valid.
-- skip: monadic

--| def List.mapIdxM.go.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    {β : Type u_1} [Monad m] (f : Nat → α → m β) : List α → Array β → m (List β)
--|   Auxiliary for `mapIdxM`: `mapIdxM.go [a₀, a₁, ...] acc = acc.toList ++ [f acc.size a₀, f
--|   (acc.size + 1) a₁, ...]`
-- skip: monadic

/-! ## Tags of operations not declared in this module -/
