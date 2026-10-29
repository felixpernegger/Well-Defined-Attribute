module

public import Mathlib.Data.Fin.VecNotation
import all Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Data.Fin.VecNotation`

Mirror of `Mathlib.Data.Fin.VecNotation` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Fin.VecNotation`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.vecEmpty.{u} {α : Type u} : Fin 0 → α
--|   `![]` is the vector with no entries.
-- total

--| def Matrix.vecCons.{u} {α : Type u} {n : ℕ} (h : α) (t : Fin n → α) : Fin n.succ → α
--|   `vecCons h t` prepends an entry `h` to a vector `t`.
--|
--|   The inverse functions are `vecHead` and `vecTail`. The notation `![a, b, ...]` expands to
--|   `vecCons a (vecCons b ...)`.
-- total

--| def Matrix.vecHead.{u} {α : Type u} {n : ℕ} (v : Fin n.succ → α) : α
--|   `vecHead v` gives the first entry of the vector `v`
-- total

--| def Matrix.vecTail.{u} {α : Type u} {n : ℕ} (v : Fin n.succ → α) : Fin n → α
--|   `vecTail v` gives a vector consisting of all entries of `v` except the first
-- total

--| def Matrix.vecAppend.{u_1} {m n : ℕ} {α : Type u_1} {o : ℕ} (ho : o = m + n)
--|    (u : Fin m → α) (v : Fin n → α) : Fin o → α
--|   `vecAppend ho u v` appends two vectors of lengths `m` and `n` to produce one of length `o = m
--|   + n`. This is a variant of `Fin.append` with an additional `ho` argument, which provides
--|   control of definitional equality for the vector length.
--|
--|   This turns out to be helpful when providing simp lemmas to reduce `![a, b, c] n`, and also
--|   means that `vecAppend ho u v 0` is valid. `Fin.append u v 0` is not valid in this case because
--|   there is no `Zero (Fin (m + n))` instance.
-- total

--| def Matrix.vecAlt0.{u} {α : Type u} {m n : ℕ} (hm : m = n + n) (v : Fin m → α)
--|    (k : Fin n) : α
--|   `vecAlt0 v` gives a vector with half the length of `v`, with only alternate elements (even-
--|   numbered).
-- total

--| def Matrix.vecAlt1.{u} {α : Type u} {m n : ℕ} (hm : m = n + n) (v : Fin m → α)
--|    (k : Fin n) : α
--|   `vecAlt1 v` gives a vector with half the length of `v`, with only alternate elements (odd-
--|   numbered).
-- total

/-! ## Tags of operations not declared in this module -/
